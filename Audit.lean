import ATLRabin

/-! # Public statements and transitive foundation audit -/
#check ATLRabin.Paper.completeness
#check ATLRabin.Paper.finite_model_of_consistent
#check ATLRabin.Paper.finite_countermodel
#check ATLRabin.Paper.next_completeness
#check ATLRabin.Mixed.Fixed.Proof

#print axioms ATLRabin.Linear.F.check_sound
#print axioms ATLRabin.Linear.Hue.all_next
#print axioms ATLRabin.Linear.Hue.pay
#print axioms ATLRabin.Linear.round_exists
#print axioms ATLRabin.Linear.finite_truth
#print axioms ATLRabin.Linear.weak_complete
#print axioms ATLRabin.Linear.sound
#print axioms ATLRabin.Linear.linear_certificate_calculus
#print axioms ATLRabin.Game.Rank.wf
#print axioms ATLRabin.Game.Arena.enter
#print axioms ATLRabin.Game.Arena.Dom.maximal
#print axioms ATLRabin.Game.Arena.Dom.cycleWin
#print axioms ATLRabin.Game.Rabin.solve
#print axioms ATLRabin.Game.Rabin.positional_determinacy
#print axioms ATLRabin.Game.Rabin.accepts_iff_GF_FG
#print axioms ATLRabin.Reaction.rebuild_history
#print axioms ATLRabin.Reaction.world_game
#print axioms ATLRabin.CGS.positive_Rabin_game
#print axioms ATLRabin.CGS.negative_Rabin_game
#print axioms ATLRabin.Reaction.positive_menus
#print axioms ATLRabin.Reaction.negative_menus
#print axioms ATLRabin.Separation.swap_until
#print axioms ATLRabin.Separation.Dir.erase_correct
#print axioms ATLRabin.Separation.Dir.pastErase_correct
#print axioms ATLRabin.Separation.Dir.toInf_correct
#print axioms ATLRabin.Separation.Dir.rabin_normal_form
#print axioms ATLRabin.Separation.Dir.compatibility_correct
#print axioms ATLRabin.Linear.Tree.finite_certificate
#print axioms ATLRabin.Separation.Guard.run_unique
#print axioms ATLRabin.Separation.Guard.finite_certificate_iff
#print axioms ATLRabin.Separation.Guard.nf_certificate
#print axioms ATLRabin.Separation.Guard.pe_certificate
#print axioms ATLRabin.Separation.Monitor.recognizes
#print axioms ATLRabin.Separation.Monitor.kappa_correct
#print axioms ATLRabin.Separation.Monitor.package_signed
#print axioms ATLRabin.CGS.outcome_first
#print axioms ATLRabin.CGS.sat_D
#print axioms ATLRabin.Cover.can_iff
#print axioms ATLRabin.CGS.edge_state
#print axioms ATLRabin.CGS.edge_path
#print axioms ATLRabin.Witness.GW
#print axioms ATLRabin.Witness.conservative_extension
#print axioms ATLRabin.Witness.GE
#print axioms ATLRabin.Paper.all_letters
#print axioms ATLRabin.Paper.recognizes
#print axioms ATLRabin.Paper.compatible
#print axioms ATLRabin.Paper.admits_signed
#print axioms ATLRabin.Paper.Schema.GW
#print axioms ATLRabin.Paper.Schema.conservative_extension
#print axioms ATLRabin.Paper.Schema.GE
#print axioms ATLRabin.Paper.Tests.oldState_embed
#print axioms ATLRabin.OneStep.Effect.represents
#print axioms ATLRabin.OneStep.Effect.actual_represents
#print axioms ATLRabin.OneStep.Effect.finite_refAct
#print axioms ATLRabin.OneStep.Effect.actual_onto
#print axioms ATLRabin.OneStep.TypedFrame.has_finite_actions
#print axioms ATLRabin.OneStep.TypedFrame.same_paths
#print axioms ATLRabin.OneStep.TypedFrame.realizes_table
#print axioms ATLRabin.Branching.regularize
#print axioms ATLRabin.CT.Model.realizes_system
#print axioms ATLRabin.CT.Reconstruction.actual_truth
#print axioms ATLRabin.CT.finite_model_property
#print axioms ATLRabin.CT.satisfiable_iff_finite
#print axioms ATLRabin.CT.Derives.c3_both
#print axioms ATLRabin.CT.Derives.linear
#print axioms ATLRabin.CT.Model.lc_valid
#print axioms ATLRabin.CT.AAData.eliminate
#print axioms ATLRabin.CT.sound_all
#print axioms ATLRabin.CT.no_model_spoiler
#print axioms ATLRabin.CT.Switches.impossible
#print axioms ATLRabin.CT.Wiring.rejection_bad
#print axioms ATLRabin.CT.refutable_of_no_finite_model
#print axioms ATLRabin.CT.finite_model_of_consistent
#print axioms ATLRabin.CT.reynolds_completeness
#print axioms ATLRabin.CT.valid_at_zero_complete

#print axioms ATLRabin.Mixed.original_state
#print axioms ATLRabin.Mixed.Deriv.localMon
#print axioms ATLRabin.Mixed.Deriv.grand
#print axioms ATLRabin.Mixed.Lower.finite_ctl_of_consistent
#print axioms ATLRabin.Mixed.finite_next
#print axioms ATLRabin.Mixed.next_completeness
#print axioms ATLRabin.Mixed.Lower.truth
#print axioms ATLRabin.Mixed.Rule.GW
#print axioms ATLRabin.Mixed.Rule.GE
#print axioms ATLRabin.Mixed.finite_full
#print axioms ATLRabin.Mixed.full_completeness
#print axioms ATLRabin.Mixed.Aux.eliminate
#print axioms ATLRabin.Mixed.Fixed.Proof.iff_mixed
#print axioms ATLRabin.Paper.next_completeness
#print axioms ATLRabin.Paper.completeness
#print axioms ATLRabin.Paper.soundness
#print axioms ATLRabin.Paper.finite_model_of_consistent
#print axioms ATLRabin.Paper.consistent_iff_finite
#print axioms ATLRabin.Paper.finite_countermodel
#print axioms ATLRabin.Paper.Tests.definition_without_first_witness

#print axioms ATLRabin.Mixed.Fixed.FinSub.subst_ext
#print axioms ATLRabin.Mixed.Fixed.FinSub.ctl_ext
#print axioms ATLRabin.Mixed.Fixed.FinSub.guard_crop
#print axioms ATLRabin.Mixed.Fixed.Proof.subFun
#print axioms ATLRabin.Mixed.Fixed.Proof.ctlFun
#print axioms ATLRabin.Mixed.Fixed.Proof.aaFun
