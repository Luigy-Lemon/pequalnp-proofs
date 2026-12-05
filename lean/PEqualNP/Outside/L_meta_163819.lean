import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818626815708364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
