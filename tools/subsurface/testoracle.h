// SPDX-License-Identifier: GPL-2.0
//
// Harness that runs Subsurface's planner over a list of profiles for the
// deco-core cross-check. It links against Subsurface and is therefore GPL-2.0,
// unlike the rest of the deco-core repository. It is built inside a Subsurface
// checkout by run.sh and is never part of the deco-core crate.
#ifndef TESTORACLE_H
#define TESTORACLE_H

#include "testbase.h"

class TestOracle : public TestBase {
	Q_OBJECT
private slots:
	void run();
};

#endif // TESTORACLE_H
