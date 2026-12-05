import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17917721235190448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
