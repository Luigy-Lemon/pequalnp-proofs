import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161739 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442765409292305 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
