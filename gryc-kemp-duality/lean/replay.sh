#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mods=(WignerComplexGaussianMoments GagatsosFockGaussianMoments GKExactData GKNormBridge ThetaDualConstants GKWeightedHolder GKPolynomialMoments GKCounterexample)
lake exe cache get
lake build Review
for m in "${mods[@]}"; do
    lake env leanchecker -v "$m"
done
