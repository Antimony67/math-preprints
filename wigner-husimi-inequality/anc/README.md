# Ancillary files

These files accompany the article "On a Wigner–Husimi inequality: one-mode bounds and multimode counterexamples". Section 10 of the article states which results are formally verified and which are proved on paper only.

## Lean 4 formalization (`lean/`)

- `Campaign/` holds the 99 source modules.
- `Campaign.lean` is the root file. It imports every entry point used in the article and prints the axioms each one depends on.
- `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` pin Lean 4.35.0 and Mathlib v4.35.0 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`).

To build and replay, install `elan`, then run:

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker Campaign
```

`lake exe cache get` downloads prebuilt Mathlib files and needs network access. Building `Campaign` prints a line `'X' depends on axioms: [propext, Classical.choice, Quot.sound]` for each entry point. `leanchecker` replays the compiled declarations in the Lean kernel.

## Exact-arithmetic certificates (`certificates/`)

Each script uses only the Python standard library and exact integer or rational arithmetic. Run each with `python3 <script>`.

| Script | Purpose |
|---|---|
| `certificates.py` | The finite cases n < 20 of Lemma 3.1 and the Laguerre norm bounds for 8 ≤ n ≤ 11 in Section 4 |
| `low_sectors.py` | The interval proof for 2 ≤ n ≤ 7 in Appendix A |
| `sector_certificate.py` | An independently written verifier of the vacuum–number margins for 2 ≤ n ≤ 11 |
