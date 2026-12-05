import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830486279621515 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
