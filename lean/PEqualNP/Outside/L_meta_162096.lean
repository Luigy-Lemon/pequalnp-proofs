import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814464492202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
