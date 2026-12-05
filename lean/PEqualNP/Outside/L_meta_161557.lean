import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23948827842385237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
