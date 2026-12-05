import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287953295060701183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
