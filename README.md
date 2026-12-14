# ATL* axiomatization via Rabin automata

[中文](README.zh-CN.md) | [English](README.md)

A Lean 4 formalization of a Hilbert calculus for the original, future-only language of alternating-time temporal logic (ATL*). For a fixed nonempty finite set of players, a state formula is derivable exactly when it is valid in concurrent game structures with pure perfect-recall strategies. Every consistent formula has a model with finitely many worlds **and** finitely many actions per player at each world. It also contains a Hilbert calculus and a completeness proof for the fragment combining CTL* with one-step (Next) coalition abilities.

A human-readable exposition of the axiomatization, including the Rabin-automata approach, the GW/GE witness-elimination principles, and the completeness argument, is available in the [expository note (PDF)](ATLstar_expository_note.pdf). The [LaTeX source](ATLstar_expository_note.tex) is also provided.

[Main theorem statements](ATLRabin/MainTheorems.lean) · [The fixed-alphabet calculus](ATLRabin/Calculus/FixedCalculus.lean) · [Proof map](docs/PROOF_MAP.md) · [Axiom audit](Audit.lean)

## The theorem

In the namespace `ATLRabin.Paper`, for `s : State (players + 1) Nat`:

| Lean declaration | What it establishes |
| --- | --- |
| `completeness s` | `Provable s ↔ Valid.{0,0} s`. No automaton, model, auxiliary certificate, or earlier completeness theorem is a hypothesis. |
| `soundness s` | Derivability implies validity with world and local action types at arbitrary universe levels. |
| `consistent_iff_finite s` | `¬ Provable s.neg ↔ FiniteModel s`. Both worlds and actions are finite on the right. |
| `finite_countermodel s` | Failure of validity at any universe levels has a small finite countermodel. |
| `next_completeness` | The base calculus is already complete for the fragment with CTL* and one-step coalition abilities. |

The [state and path syntax](ATLRabin/Semantics/StrategicSyntax.lean) distinguishes a coalition's present choice from its opponents' simultaneous choices. Its strategy may inspect the full observed world history, not opponents' hidden actions. A nested coalition formula selects its own strategy at its current world. Validity does not assume finite games or finite memory. The result is weak completeness (individual formulas), not strong completeness for infinite sets of premises.

## How the proof works

1. **Reduce the path objective.** Translate a future LTL template and its negation separately into finite Rabin conditions on past observations. Each accepting pair must witness both finitely many forbidden visits and infinitely many required visits. Finite linear derivation trees certify the normal form and the elimination of past from the edge condition. See [signed certificates](ATLRabin/Automata/PaperCertificates.lean).
2. **Introduce and eliminate witnesses.** The axiom GW reads `ℰ → 𝒢`, where ℰ describes local witness marks and 𝒢 the old strategic assertion. GE infers `𝒢 → χ` from `ℰ → χ` when the auxiliary marks are fresh for the old conclusion. Its proof expands a model while preserving every old formula. It does **not** assert that arbitrary marks in the original model satisfy ℰ. See [GW](ATLRabin/Semantics/SchemaSound.lean) and [GE](ATLRabin/Semantics/SchemaElimination.lean).
3. **Build an actual finite game.** The Reynolds CTL* base and the one-step coalition representation yield finite concurrent models. Innermost strategic elimination then handles arbitrary strategic nesting; finite alphabet restrictions on each substitution recover the calculus over one fixed countable stock of atoms. See the [dependency map](docs/PROOF_MAP.md).

## Build and verify

Use the Lean toolchain pinned in [lean-toolchain](lean-toolchain) (4.33.0-rc1). This is a single Lake package with no external Lean package dependencies.

```sh
lake build
lake env lean --trust=0 Audit.lean
python3 scripts/check.py --clean --replay --fresh
```

The last command scans project sources for placeholders and unsafe shortcuts, checks the transitive axiom set of every listed theorem, replays each compiled project module, and reconstructs the main theorem and its imports in a fresh kernel environment. The permitted standard axioms are `propext`, `Classical.choice`, and `Quot.sound`. The source implements certificate checking for its linear derivation trees; it does not provide a separate executable checker for arbitrary serialized ATL* proofs.

For a short adversarial reading, start with the [Rabin, freshness, and simultaneous-choice tests](ATLRabin/Tests/PaperTests.lean) and the [one-world counterexample to the invalid converse of GW](ATLRabin/Tests/MainTests.lean).

## Related work and provenance

Mingzheng Lu's [ATLstar-Lean](https://github.com/ming65313/ATLstar-Lean) also treats full ATL* under pure-strategy, perfect-recall semantics. Its first project uses finite-memory and witness-substitution rules. See its [citation metadata](https://github.com/ming65313/ATLstar-Lean/blob/main/CITATION.cff). The present implementation follows a separate Rabin normal-form and conservative-expansion proof and does not import that library. We make no claim to the first axiomatization or the first Lean formalization of ATL*.

Lu's repository also establishes that ATL* admits no sound and complete calculus with finitely many fixed rule templates and theorem-level uniform substitution in the original language. The present work additionally provides a Hilbert calculus and a completeness proof for the fragment combining CTL* with one-step (Next) coalition abilities.

Mathematical background includes Mark Reynolds's [*An axiomatization of full Computation Tree Logic*](https://doi.org/10.2307/2695091) and Ian Hodkinson and Mark Reynolds's [*Separation — past, present, and future*](https://www.doc.ic.ac.uk/~imh/papers/sep.pdf).

According to the project author's account, Astra 6 produced the natural-language proof draft on November 17, 2026. This repository was implemented on December 8 and checked on December 11.

## Contributors

- [FinalFantasy27](https://github.com/FinalFantasy27)

