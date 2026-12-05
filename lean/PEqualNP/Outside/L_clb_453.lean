import Mathlib
import PEqualNP.Outside.L_clb_246

namespace PEqualNP.Outside.L_clb_453

private lemma prime_m127 : Nat.Prime (2 ^ 127 - 1) := by
  have h : (mersenne 127).Prime := lucas_lehmer_sufficiency 127 (by decide) (by norm_num)
  simpa [mersenne] using h

private lemma log2_m127 : Nat.log 2 (2 ^ 127 - 1) = 126 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · norm_num
  · norm_num

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)) h1

private lemma pow_lines_le (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  have hpos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le hpos).2
  have hq2d : q ^ d ≤ q ^ (2 * d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul1 : q ^ (2 * d - 2) * (q * (q - 1)) = q ^ (2 * d) - q ^ (2 * d - 1) := by
    have h1 : q ^ (2 * d - 2) * q = q ^ (2 * d - 1) := by
      rw [← pow_succ, show 2 * d - 2 + 1 = 2 * d - 1 by omega]
    have h2 : q ^ (2 * d - 1) * q = q ^ (2 * d) := by
      rw [← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega]
    rw [← mul_assoc, h1, Nat.mul_sub_left_distrib, h2, mul_one]
  have hmul2 : q ^ d * (q ^ d - 1) = q ^ (2 * d) - q ^ d := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show d + d = 2 * d by omega]
  rw [hmul1, hmul2]
  exact Nat.sub_le_sub_left hq2d _

private lemma pow_pack4 (a b c d : ℕ) :
    4 * (2 ^ a) ^ 2 * 2 ^ b * (2 ^ c) ^ d = 2 ^ (2 + 2 * a + b + c * d) := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm a 2, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]

private lemma pow_pack3 (a c : ℕ) :
    4 * (2 ^ a) ^ 2 * (2 ^ a) ^ c = 2 ^ (2 + 2 * a + a * c) := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm a 2, ← pow_mul, ← pow_add, ← pow_add]

private lemma clb453_core (q L m r t l k s M : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hq : Nat.Prime q) (hq2 : 2 ≤ q) (hq_ge : 2 ^ 126 ≤ q) (hq_le : q ≤ 2 ^ 127)
    (hqb : 2 ^ 127 * 7 ≤ 8 * q)
    (hL : L = 2 ^ 362) (hm : m = 2 ^ 144)
    (hr : r = 70) (ht : t = 10) (hl : l = 32000) (hk : k = 1073741824)
    (hs : s = 49773824) (hM : M = 149321472)
    (hbase : 2 ^ 19 ≤ q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2))
    (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hNot : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 362)
    (hEval : ∀ x : Fin (q ^ 3 * (q ^ 3 - 1) / 2) → Bool,
      (C.eval (List.ofFn x) = true ↔
        (∃ K : Finset (Fin (q ^ 3)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) :
    2 ^ 600000 ≤ C.size + 365 := by
  have hq3_le : q ^ 3 ≤ 2 ^ 381 := by
    calc q ^ 3 ≤ (2 ^ 127) ^ 3 := Nat.pow_le_pow_left hq_le 3
      _ = 2 ^ (127 * 3) := by rw [← pow_mul]
      _ = 2 ^ 381 := by rw [show 127 * 3 = 381 by decide]
  have hlines_ge : 2 ^ 504 ≤ q ^ 3 * (q ^ 3 - 1) / (q * (q - 1)) := by
    have h1 := pow_lines_le q 3 hq2 (by decide)
    have h2 : 2 ^ 504 ≤ q ^ (2 * 3 - 2) := by
      calc 2 ^ 504 = 2 ^ (126 * 4) := by rw [show 126 * 4 = 504 by decide]
        _ = (2 ^ 126) ^ 4 := by rw [pow_mul]
        _ ≤ q ^ 4 := Nat.pow_le_pow_left hq_ge 4
    exact le_trans h2 h1
  have hlines_le : q ^ 3 * (q ^ 3 - 1) / (q * (q - 1)) ≤ 2 ^ 762 := by
    calc q ^ 3 * (q ^ 3 - 1) / (q * (q - 1))
        ≤ q ^ 3 * (q ^ 3 - 1) := Nat.div_le_self _ _
      _ ≤ q ^ 3 * q ^ 3 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 2 ^ 381 * 2 ^ 381 := Nat.mul_le_mul hq3_le hq3_le
      _ = 2 ^ (381 + 381) := by rw [← pow_add]
      _ = 2 ^ 762 := by rw [show 381 + 381 = 762 by decide]
  have hdeg_le : (q ^ 3 - 1) / (q - 1) ≤ 2 ^ 381 :=
    le_trans (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) hq3_le
  have hbound := PEqualNP.Outside.L_clb_246 q 3 L m r t s M k l 362 C
    hq (by decide)
    (by rw [hm]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 144)))
    (by omega) (by omega) (by omega) (by omega)
    (by
      have h1 := pow_lines_le q 3 hq2 (by decide)
      have h2 : 2 * m * L ≤ q ^ 4 := by
        have h2mL : 2 * m * L = 2 ^ 507 := by
          rw [hm, hL, ← pow_succ', ← pow_add, show 144 + 1 + 362 = 507 by decide]
        have hq4 : 2 ^ 507 ≤ q ^ 4 := by
          have h4 : (2 ^ 127 * 7) ^ 4 ≤ (8 * q) ^ 4 := Nat.pow_le_pow_left hqb 4
          have hmul : 2 ^ 12 * 2 ^ 507 ≤ 2 ^ 12 * q ^ 4 := by
            calc 2 ^ 12 * 2 ^ 507 = 2 ^ (12 + 507) := by rw [← pow_add]
              _ = 2 ^ (508 + 11) := by rw [show 12 + 507 = 508 + 11 by decide]
              _ = 2 ^ 508 * 2 ^ 11 := by rw [pow_add]
              _ ≤ 2 ^ 508 * 7 ^ 4 := Nat.mul_le_mul_left _ (by decide)
              _ = 2 ^ (127 * 4) * 7 ^ 4 := by rw [show 127 * 4 = 508 by decide]
              _ = (2 ^ 127 * 7) ^ 4 := by rw [mul_pow, pow_mul]
              _ ≤ (8 * q) ^ 4 := h4
              _ = 2 ^ 12 * q ^ 4 := by rw [mul_pow, show (8 : ℕ) ^ 4 = 2 ^ 12 by decide]
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        rw [h2mL]; exact hq4
      exact le_trans h2 h1)
    (by
      have h16m : 16 * m < 2 ^ 504 := by
        rw [hm, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
      exact lt_of_lt_of_le h16m hlines_ge)
    (by
      have hch : q.choose r ≤ q ^ r := choose_le_pow q r
      have h1 : 4 * (q ^ 3) ^ 2 * ((q ^ 3 - 1) / (q - 1)) * q.choose r ≤ 2 ^ (2 + 2 * 381 + 381 + 127 * r) := by
        calc 4 * (q ^ 3) ^ 2 * ((q ^ 3 - 1) / (q - 1)) * q.choose r
            ≤ 4 * (2 ^ 381) ^ 2 * 2 ^ 381 * (2 ^ 127) ^ r := by
              have hqr : q.choose r ≤ (2 ^ 127) ^ r := le_trans hch (Nat.pow_le_pow_left hq_le r)
              gcongr
          _ = 2 ^ (2 + 2 * 381 + 381 + 127 * r) := pow_pack4 381 381 127 r
      have h2 : 2 ^ (2 + 2 * 381 + 381 + 127 * r) < m ^ r := by
        rw [hm, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 h2)
    (by
      have hch : q.choose t ≤ q ^ t := choose_le_pow q t
      have h1 : 4 * (q ^ 3) ^ 2 * (q ^ 3 * (q ^ 3 - 1) / (q * (q - 1))) * q.choose t
          ≤ 2 ^ (2 + 2 * 381 + 762 + 127 * t) := by
        calc 4 * (q ^ 3) ^ 2 * (q ^ 3 * (q ^ 3 - 1) / (q * (q - 1))) * q.choose t
            ≤ 4 * (2 ^ 381) ^ 2 * 2 ^ 762 * (2 ^ 127) ^ t := by
              have hqt : q.choose t ≤ (2 ^ 127) ^ t := le_trans hch (Nat.pow_le_pow_left hq_le t)
              gcongr
          _ = 2 ^ (2 + 2 * 381 + 762 + 127 * t) := pow_pack4 381 762 127 t
      have h2 : 2 ^ (2 + 2 * 381 + 762 + 127 * t) < m ^ (2 * t) := by
        rw [hm, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 h2)
    (by rw [hM, ht, hs, hr]; norm_num)
    (by
      have hch : (q ^ 3).choose s ≤ (q ^ 3) ^ s := choose_le_pow (q ^ 3) s
      have h1 : 4 * (q ^ 3) ^ 2 * (q ^ 3).choose s ≤ 2 ^ (2 + 2 * 381 + 381 * s) := by
        calc 4 * (q ^ 3) ^ 2 * (q ^ 3).choose s
            ≤ 4 * (q ^ 3) ^ 2 * (q ^ 3) ^ s := Nat.mul_le_mul_left _ hch
          _ ≤ 4 * (2 ^ 381) ^ 2 * (2 ^ 381) ^ s := by gcongr
          _ = 2 ^ (2 + 2 * 381 + 381 * s) := pow_pack3 381 s
      have h2 : 2 ^ (2 + 2 * 381 + 381 * s) < m ^ M := by
        rw [hm, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 h2)
    (by rw [hL])
    (by omega)
    (by omega)
    (by rw [hl, hk, hs])
    hC hNot hEval
  have hpow : 2 ^ 600000 ≤ (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
    calc 2 ^ 600000
        ≤ 2 ^ (19 * l) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 19) ^ l := by rw [pow_mul]
      _ ≤ (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := Nat.pow_le_pow_left hbase l
  have hfin : 2 ^ 600000 ≤ C.size + 362 + 3 := le_trans hpow hbound
  rw [Nat.add_assoc] at hfin
  exact hfin

end PEqualNP.Outside.L_clb_453

theorem PEqualNP.Outside.L_clb_453 : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 362 →
  (∀ x : Fin ((2 ^ 127 - 1) ^ 3 * ((2 ^ 127 - 1) ^ 3 - 1) / 2) → Bool,
    (C.eval (List.ofFn x) = true ↔
      (∃ K : Finset (Fin ((2 ^ 127 - 1) ^ 3)), K.card = 1073741824 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  2 ^ 600000 ≤ C.size + 365 := by
  intro C hC hNot hEval
  refine PEqualNP.Outside.L_clb_453.clb453_core
    (2 ^ 127 - 1) (2 ^ 362) (2 ^ 144) 70 10 32000 1073741824 49773824 149321472 C
    PEqualNP.Outside.L_clb_453.prime_m127
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (by rw [PEqualNP.Outside.L_clb_453.log2_m127]; norm_num)
    hC hNot hEval
