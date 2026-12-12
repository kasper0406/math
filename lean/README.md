# Lean proofs

* [001. Product count and coefficient growth](docs/001.md)

With Elan installed, run the following commands in this directory.

```sh
lake exe cache get
lake build
lake env lean Growth.lean
lake env lean Grid.lean
```

The version files pin Lean and Mathlib 4.19.0. The modules can also be checked directly with Lean when the compiled dependencies are on `LEAN_PATH`. The axiom reports in both files use only `propext`, `Classical.choice` and `Quot.sound`. No external comparator run is claimed.
