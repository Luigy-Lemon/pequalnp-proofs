import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163803 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542123525476224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
