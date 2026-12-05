import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578675245331772403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
