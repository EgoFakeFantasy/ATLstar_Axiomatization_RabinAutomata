# Proof map

All declarations below live in the namespace `ATLRabin`. “Finite model” means both finitely many worlds and finitely many actions for each player at every world. The only finiteness hypothesis on validity is that the player set is fixed, finite and nonempty.

| Step | Kernel entry point | Code |
| --- | --- | --- |
| Native two-sorted semantics | `CGS.StateSat`, `CGS.PathSat` | [StrategicSyntax](../ATLRabin/Semantics/StrategicSyntax.lean) |
| Complete word calculus for finite certificates | `Linear.linear_certificate_calculus` | [LinearSound](../ATLRabin/LTL/LinearSound.lean) |
| Future LTL to signed pure-past Rabin conditions | `Separation.Dir.rabin_normal_form`, `Paper.admits_signed` | [RabinNormalForm](../ATLRabin/Automata/RabinNormalForm.lean), [PaperCertificates](../ATLRabin/Automata/PaperCertificates.lean) |
| Determinacy and positional play on the entire Rabin winning region | `Game.Rabin.positional_determinacy` | [PositionalDetermination](../ATLRabin/Games/PositionalDetermination.lean) |
| Actual simultaneous games with unrestricted world-history strategies | `CGS.positive_Rabin_game`, `CGS.negative_Rabin_game` | [ConcurrentRabin](../ATLRabin/Games/ConcurrentRabin.lean) |
| GW, old-language conservative expansion, GE | `Paper.Schema.GW`, `Paper.Schema.conservative_extension`, `Paper.Schema.GE` | [SchemaSound](../ATLRabin/Semantics/SchemaSound.lean), [SchemaElimination](../ATLRabin/Semantics/SchemaElimination.lean) |
| Finite-model property and exact Reynolds calculus | `CT.finite_model_property`, `CT.reynolds_completeness` | [CTLFiniteModel](../ATLRabin/CTL/CTLFiniteModel.lean), [ReynoldsCalculus](../ATLRabin/CTL/ReynoldsCalculus.lean), [ReynoldsComplete](../ATLRabin/CTL/ReynoldsComplete.lean) |
| Mixed CTL* / one-step coalition completeness | `Mixed.finite_next`, `Paper.next_completeness` | [CoalitionReduction](../ATLRabin/Coalitions/CoalitionReduction.lean), [NextCompleteness](../ATLRabin/Coalitions/NextCompleteness.lean) |
| All nested strategic occurrences eliminated | `Mixed.F.Cut.consistent`, `Mixed.F.Cut.reconstruct`, `Mixed.finite_full` | [InnermostCut](../ATLRabin/Calculus/InnermostCut.lean), [RabinCompleteness](../ATLRabin/Calculus/RabinCompleteness.lean) |
| Single fixed alphabet, mixed AA, and original-language statements | `Mixed.Fixed.Proof.iff_mixed`, `Paper.completeness`, `Paper.consistent_iff_finite` | [StrategicAuxiliary](../ATLRabin/Calculus/StrategicAuxiliary.lean), [FixedCalculus](../ATLRabin/Calculus/FixedCalculus.lean), [MainTheorems](../ATLRabin/MainTheorems.lean) |

## Three places where the distinctions matter

1. A Rabin condition requires one pair with **both** finitely many visits to the forbidden set and infinitely many visits to the required set. The positive and negative templates are independently supplied with finite normal-form and past-elimination certificates. Past operators occur only in that certificate layer, not in the original object language.
2. GE is an inference from `ℰ → χ` to `𝒢 → χ`, with all witness markers absent from the old conclusion, even inside nested strategic operators. It does not say that `𝒢 → ℰ` holds with the original arbitrary valuation. The signed menus live on a deterministic incoming-edge expansion. Determination of the next copy by the current copy and observed next old world prevents hidden joint actions from leaking into strategy histories.
3. The original validity question permits arbitrary worlds and action domains. Positionality is proved for the Rabin-winning side; the other side is not assumed positional by symmetry. To obtain the finite-model theorem, a finite mixed CTL* model is reconstructed with **all** actual successors, not just one representative of each Boolean type. Liveness and negative one-step ability retain the original quantifier order.

The two-sorted state theorem is a weak-completeness theorem, not strong completeness for infinite sets of premises. `Paper.soundness` is universe-polymorphic. `Paper.completeness` compares the fixed calculus against all games at the displayed small universes. `Paper.finite_countermodel` ensures that failure in arbitrary universes already has a small finite counterexample.

