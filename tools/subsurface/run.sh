#!/usr/bin/env bash
# Regenerate tests/it/fixtures/subsurface.json by running Subsurface's planner.
#
# One-off and manual: nothing here runs in CI. Needs podman (or docker, via
# ENGINE=docker) and network access. The first run builds Subsurface from
# source inside a Debian container, which takes a while; later runs reuse the
# container and rebuild only the harness.
#
#   tools/subsurface/run.sh
#
# Subsurface is GPL-2.0. It is only ever built and run inside the container;
# the harness (testoracle.*) links against it and carries the same licence.
# The deco-core repository keeps only the numbers it produces.
set -euo pipefail

ENGINE="${ENGINE:-podman}"
CONTAINER="${CONTAINER:-deco-core-subsurface}"
COMMIT=a156ece900edc21e7d5f78f059e9d3935a29f8b7
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

if ! "$ENGINE" container exists "$CONTAINER" 2>/dev/null; then
	"$ENGINE" run -d --name "$CONTAINER" docker.io/library/debian:trixie sleep infinity
fi
"$ENGINE" start "$CONTAINER" >/dev/null

# Dependencies and build steps follow Subsurface's own Debian Qt 6 CI workflow
# (.github/workflows/linux-debian-generic-qt6.yml).
"$ENGINE" exec -i "$CONTAINER" bash -euo pipefail <<EOF
if [ ! -x /src/subsurface/build/tests/TestPlan ]; then
	export DEBIAN_FRONTEND=noninteractive
	apt-get update -q
	apt-get install -y -q \
		autoconf automake bzip2 cmake ninja-build g++ git libcrypto++-dev libcurl4-gnutls-dev \
		libgit2-dev libsqlite3-dev libssh2-1-dev libssl-dev \
		libtool libusb-1.0-0-dev libxml2-dev libxslt1-dev libzip-dev make \
		pkg-config xvfb libbluetooth-dev libmtp-dev libraw-dev mdbtools-dev \
		libqt6qml6 libqt6quick6 qt6-svg-dev libqt6svg6 qt6-5compat-dev \
		qml6-module-qtpositioning qml6-module-qtlocation \
		qmake6 qt6-location-dev qt6-connectivity-dev qt6-base-private-dev \
		qml6-module-qtquick qt6-declarative-dev qt6-tools-dev qt6-tools-dev-tools \
		qt6-positioning-dev qt6-declarative-private-dev qt6-shadertools-dev
	git config --global user.email oracle@localhost
	git config --global user.name oracle
	mkdir -p /src && cd /src
	[ -d subsurface ] || git clone -q https://github.com/subsurface/subsurface.git
	cd subsurface && git checkout -q $COMMIT && git submodule update --init --recursive -q
	cd /src && bash -e subsurface/scripts/build.sh -desktop -build-with-qt6 -build-tests
fi
EOF

"$ENGINE" cp "$HERE/testoracle.h" "$CONTAINER:/src/subsurface/tests/testoracle.h"
"$ENGINE" cp "$HERE/testoracle.cpp" "$CONTAINER:/src/subsurface/tests/testoracle.cpp"
python3 -I "$HERE/generate.py" profiles > "$WORK/profiles.json"
"$ENGINE" cp "$WORK/profiles.json" "$CONTAINER:/tmp/profiles.json"

"$ENGINE" exec -i "$CONTAINER" bash -euo pipefail <<'EOF'
cd /src/subsurface
grep -q 'TestOracle' tests/CMakeLists.txt ||
	sed -i 's/^TEST(TestPlan testplan.cpp)$/&\nTEST(TestOracle testoracle.cpp)/' tests/CMakeLists.txt
cd /src/subsurface/build
cmake . >/dev/null
make -j"$(nproc)" TestOracle
ORACLE_IN=/tmp/profiles.json ORACLE_OUT=/tmp/results.json ./tests/TestOracle
EOF

"$ENGINE" cp "$CONTAINER:/tmp/results.json" "$WORK/results.json"
python3 -I "$HERE/generate.py" merge "$WORK/profiles.json" "$WORK/results.json" \
	> "$ROOT/tests/it/fixtures/subsurface.json"
echo "wrote tests/it/fixtures/subsurface.json"
