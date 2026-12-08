#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lake exe cache get
lake build FiniteWeights
lake env leanchecker -v FiniteWeights
