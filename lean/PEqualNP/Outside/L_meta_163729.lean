import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4995975594443625813 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
