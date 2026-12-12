// SPDX-License-Identifier: GPL-2.0
//
// Runs Subsurface's Bühlmann planner over the profiles in $ORACLE_IN and writes
// what it planned to $ORACLE_OUT. See testoracle.h for licensing.
#include "testoracle.h"
#include "core/deco.h"
#include "core/dive.h"
#include "core/planner.h"
#include "core/pref.h"
#include "core/units.h"

#include <QFile>
#include <QJsonArray>
#include <QJsonDocument>
#include <QJsonObject>

// The settings deco-core's side of the comparison mirrors. Everything that
// would add time deco-core does not model is turned off.
static void setupPrefs()
{
	prefs = default_prefs;
	prefs.unit_system = METRIC;
	prefs.units.length = units::METERS;
	prefs.planner_deco_mode = BUEHLMANN;
	// One ascent rate everywhere: 9 m/min is exactly 150 mm/s.
	prefs.ascrate75 = 9000 / 60;
	prefs.ascrate50 = 9000 / 60;
	prefs.ascratestops = 9000 / 60;
	prefs.ascratelast6m = 9000 / 60;
	prefs.last_stop = false;          // last stop at 3 m
	prefs.min_switch_duration = 0;    // gas switches take no time
	prefs.switch_at_req_stop = false;
	prefs.doo2breaks = false;
	prefs.surface_segment = 0;
	prefs.decopo2 = 1600;
}

static gasmix mix(const QJsonArray &percent)
{
	return gasmix { fraction_t { .permille = percent[0].toInt() * 10 },
			fraction_t { .permille = percent[1].toInt() * 10 } };
}

static QJsonObject runOne(const QJsonObject &profile)
{
	setupPrefs();

	dive d;
	diveplan dp;
	dp.salinity = 10300;
	dp.surface_pressure = 1_atm;
	dp.gflow = profile["gf_low"].toInt();
	dp.gfhigh = profile["gf_high"].toInt();
	dp.bottomsac = prefs.bottomsac;
	dp.decosac = prefs.decosac;

	QJsonArray deco = profile["deco_gases"].toArray();
	// Highest index first: cylinder pointers are not stable across growth.
	d.get_or_create_cylinder(deco.size());
	for (int i = 0; i <= deco.size(); i++) {
		cylinder_t *cyl = d.get_or_create_cylinder(i);
		cyl->gasmix = i == 0 ? mix(profile["bottom_gas"].toArray()) : mix(deco[i - 1].toArray());
		cyl->type.size = 100_l; // plenty: gas supply must never constrain the plan
		cyl->type.workingpressure = 300_bar;
		cyl->cylinder_use = OC_GAS;
	}
	reset_cylinders(&d, true);

	for (int i = 1; i <= deco.size(); i++) {
		depth_t at = d.gas_mod(d.get_cylinder(i)->gasmix, 1600_mbar, 3_m);
		plan_add_segment(dp, 0, at, i, 0, true, OC);
	}
	depth_t depth { .mm = profile["depth"].toInt() * 1000 };
	int droptime = profile["droptime_s"].toInt();
	int bottom = profile["bottom_time"].toInt() * 60;
	plan_add_segment(dp, droptime, depth, 0, 0, true, OC);
	plan_add_segment(dp, bottom - droptime, depth, 0, 0, true, OC);

	deco_state ds;
	deco_state_cache cache;
	std::vector<decostop> table;
	planner_error_t error = plan(&ds, dp, &d, 0, 60, cache, true, false, &table);

	QJsonArray stops;
	for (const decostop &stop: table) {
		if (stop.time > 0)
			stops.append(QJsonArray { stop.depth, stop.time });
	}
	QJsonObject out;
	out["id"] = profile["id"];
	out["error"] = static_cast<int>(error);
	out["stops"] = stops;
	out["runtime_s"] = static_cast<int>(d.dcs[0].duration.seconds);
	out["gf_low_pressure_bar"] = ds.gf_low_pressure_this_dive;
	return out;
}

void TestOracle::run()
{
	QFile in(qEnvironmentVariable("ORACLE_IN"));
	QVERIFY(in.open(QIODevice::ReadOnly));
	QJsonArray profiles = QJsonDocument::fromJson(in.readAll()).array();
	QVERIFY(!profiles.isEmpty());

	QJsonArray results;
	for (const QJsonValue &profile: profiles)
		results.append(runOne(profile.toObject()));

	QFile out(qEnvironmentVariable("ORACLE_OUT"));
	QVERIFY(out.open(QIODevice::WriteOnly));
	out.write(QJsonDocument(results).toJson(QJsonDocument::Compact));
}

QTEST_GUILESS_MAIN(TestOracle)
