import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070969245763694784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
