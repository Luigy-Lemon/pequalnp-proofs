import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422813181650598650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
