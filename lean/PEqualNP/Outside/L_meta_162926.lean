import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038276221133266976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
