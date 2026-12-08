#!/bin/sh
# Run from this directory on a server compute node with the pinned Lean toolchain.
set -eu
lake exe cache get
lake build CriticalGaussian
lake env leanchecker -v CriticalGaussian
