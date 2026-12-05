import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24970_aux

open PEqualNP.UniformTemplate

private lemma testBit_maskOf_aux (p : ℕ → Bool) :
    ∀ (N t : ℕ),
      Nat.testBit ((List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0) t =
        (decide (t < N) && p t)
  | 0, t => by simp
  | N + 1, t => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := testBit_maskOf_aux p N t
    by_cases hp : p N = true
    · simp only [hp, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases ht : t < N
      · have hlt2 : t < N + 1 := by omega
        have hge : ¬ (N ≤ t) := by omega
        simp [ht, hlt2, hge]
      · by_cases heq : t = N
        · subst heq; simp [hp]
        · have hlt2 : ¬ (t < N + 1) := by omega
          have hsub : t - N ≠ 0 := by omega
          have htb : Nat.testBit 1 (t - N) = false :=
            Bool.eq_false_iff.mpr (fun h => hsub (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
          simp [ht, hlt2, htb]
    · have hpf : p N = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases ht : t < N
      · have hlt2 : t < N + 1 := by omega
        simp [ht, hlt2]
      · by_cases heq : t = N
        · subst heq; simp [hpf]
        · have hlt2 : ¬ (t < N + 1) := by omega
          simp [ht, hlt2]

private lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) :=
  testBit_maskOf_aux p N t

private lemma maskOf_aux_lt (p : ℕ → Bool) :
    ∀ N : ℕ, (List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0 < 2 ^ N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := maskOf_aux_lt p N
    have hpow : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 <<< N < 2 ^ (N + 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpow
    split_ifs
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) h1
    · exact Nat.lt_trans ih hpow

private lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N :=
  maskOf_aux_lt p N

private lemma eq_two_pow_sub_one_iff {x N : ℕ} (hx : x < 2 ^ N) :
    x = 2 ^ N - 1 ↔ ∀ t : ℕ, t < N → Nat.testBit x t = true := by
  constructor
  · intro heq t ht
    rw [heq, Nat.testBit_two_pow_sub_one]; simp [ht]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · have hle : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      have hfalse : Nat.testBit x t = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)
      simp [ht, hfalse]

private lemma getRel_lt_of_forall {l : List ℕ} {B : ℕ} (hB : 0 < B) (hl : ∀ x ∈ l, x < B) (i : ℕ) :
    getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i - 1]? with
  | none => simpa using hB
  | some v => exact hl v (List.mem_of_getElem? h)

private lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (hcur : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E _ _ => exact maskOf_lt (n ^ r) _
  | eq _ _ => exact maskOf_lt (n ^ r) _
  | lt _ _ => exact maskOf_lt (n ^ r) _
  | and _ k => exact Nat.and_lt_two_pow _ (getRel_lt_of_forall hpos hcur k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt_of_forall hpos hcur i) (getRel_lt_of_forall hpos hcur k)
  | not i => exact Nat.xor_lt_two_pow (by omega) (getRel_lt_of_forall hpos hcur i)
  | ex _ _ => exact maskOf_lt (n ^ r) _
  | prev i => exact getRel_lt_of_forall hpos hprv i

private lemma foldl_round_lt (n r m : ℕ) (prv : List ℕ) (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x < 2 ^ (n ^ r)
  | [], cur, hcur => hcur
  | rl :: rs, cur, hcur => by
    simp only [List.foldl_cons]
    apply foldl_round_lt n r m prv hprv rs (cur ++ [evalRule n r m prv cur rl])
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hcur x hx
    · exact evalRule_lt n r m prv cur rl hprv hcur

private lemma iter_lt (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      (∀ x ∈ s, x < 2 ^ (n ^ r)) →
      ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r)
  | 0, _, hs => hs
  | k + 1, s, hs => iter_lt n r m rules k _ (foldl_round_lt n r m s hs rules [] (by simp))

private lemma getRel_map_zero (rules : List Rule) (i : ℕ) :
    getRel (rules.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (rules.map fun _ => 0)[i - 1]? with
  | none => rfl
  | some v =>
    have hmem : v ∈ rules.map fun _ => 0 := List.mem_of_getElem? h
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    rfl

-- Base-n digit / setDig arithmetic
private lemma setDig_decomp (n t a v : ℕ) (hn : 1 ≤ n) :
    let P := n ^ (a - 1)
    setDig n t a v = (t / (P * n)) * (P * n) + v * P + t % P := by
  intro P
  unfold setDig dig
  have hPpos : 0 < P := Nat.pow_pos (by omega)
  have hdiv1 : t = (t / P) * P + t % P := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t P).symm
  have hdiv2 : t / P = (t / (P * n)) * n + (t / P) % n := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm ((t / P) / n) n]
    exact (Nat.div_add_mod (t / P) n).symm
  have hmul : (t / P) * P = (t / (P * n)) * (P * n) + ((t / P) % n) * P := by
    calc (t / P) * P = ((t / (P * n)) * n + (t / P) % n) * P := by rw [← hdiv2]
      _ = (t / (P * n)) * (P * n) + ((t / P) % n) * P := by ring
  change t - (t / P) % n * P + v * P = t / (P * n) * (P * n) + v * P + t % P
  omega

private lemma setDig_lt {n r t a v : ℕ} (hn : 1 ≤ n) (ht : t < n ^ r)
    (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1)
  have hPpos : 0 < P := Nat.pow_pos (by omega)
  have hrem : t % P < P := Nat.mod_lt t hPpos
  have hpow : n ^ r = (P * n) * n ^ (r - a) := by
    have h1 : P * n = n ^ a := by
      have : a = (a - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.pow_succ]
    rw [h1, ← Nat.pow_add, Nat.add_sub_of_le har]
  have hq : t / (P * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hPpos (by omega))]
    rw [Nat.mul_comm, ← hpow]
    exact ht
  have h1 : v * P + t % P < P * n := by nlinarith
  have h2 : (t / (P * n) + 1) * (P * n) ≤ n ^ (r - a) * (P * n) :=
    Nat.mul_le_mul_right (P * n) hq
  nlinarith

private lemma dig_setDig_self {n t a v : ℕ} (hn : 1 ≤ n) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1)
  have hPpos : 0 < P := Nat.pow_pos (by omega)
  have hrem : t % P < P := Nat.mod_lt t hPpos
  unfold dig
  have hrew : t / (P * n) * (P * n) + v * P + t % P = t % P + (t / (P * n) * n + v) * P := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hPpos, Nat.div_eq_of_lt hrem, Nat.zero_add,
      Nat.mul_comm (t / (P * n)) n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private lemma dig_setDig_ne {n t a b v : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1)
  set Q := n ^ (b - 1)
  have hPpos : 0 < P := Nat.pow_pos (by omega)
  have hQpos : 0 < Q := Nat.pow_pos (by omega)
  have hrem : t % P < P := Nat.mod_lt t hPpos
  have ht_decomp : t = (t / (P * n)) * (P * n) + dig n t a * P + t % P := by
    have h1 := setDig_decomp n t a (dig n t a) hn
    unfold setDig at h1
    have hle : dig n t a * P ≤ t := by
      have hdiv := Nat.div_add_mod t P
      rw [Nat.mul_comm] at hdiv
      have hle1 : t / P % n ≤ t / P := Nat.mod_le _ _
      have hle2 : t / P % n * P ≤ t / P * P := Nat.mul_le_mul_right P hle1
      change (t / P) % n * P ≤ t
      omega
    have heq : t - dig n t a * n ^ (a - 1) + dig n t a * n ^ (a - 1) = t := Nat.sub_add_cancel hle
    rw [heq] at h1
    exact h1
  have hda : dig n t a < n := Nat.mod_lt _ (by omega)
  by_cases hlt : b < a
  · -- Q * n divides P
    have hpow : P = Q * n * n ^ (a - b - 1) := by
      have : a - 1 = (b - 1) + 1 + (a - b - 1) := by omega
      calc P = n ^ ((b - 1) + 1 + (a - b - 1)) := by rw [← this]
        _ = n ^ (b - 1) * n ^ 1 * n ^ (a - b - 1) := by rw [Nat.pow_add, Nat.pow_add]
        _ = Q * n * n ^ (a - b - 1) := by simp [Q]
    let k := n ^ (a - b - 1)
    have hPeq : P = (n * k) * Q := by rw [hpow]; ring
    unfold dig
    have hrew1 : t / (P * n) * (P * n) + v * P + t % P =
        t % P + ((t / (P * n) * n + v) * (n * k)) * Q := by rw [hPeq]; ring
    have hrew2 : t / (P * n) * (P * n) + ((t / P) % n) * P + t % P =
        t % P + ((t / (P * n) * n + (t / P) % n) * (n * k)) * Q := by rw [hPeq]; ring
    conv_rhs => rw [ht_decomp]
    unfold dig
    rw [hrew1, hrew2, Nat.add_mul_div_right _ _ hQpos, Nat.add_mul_div_right _ _ hQpos]
    have hm1 : (t % P / Q + (t / (P * n) * n + v) * (n * k)) % n = (t % P / Q) % n := by
      rw [show (t / (P * n) * n + v) * (n * k) = n * ((t / (P * n) * n + v) * k) by ring,
          Nat.add_mul_mod_self_left]
    have hm2 : (t % P / Q + (t / (P * n) * n + (t / P) % n) * (n * k)) % n = (t % P / Q) % n := by
      rw [show (t / (P * n) * n + (t / P) % n) * (n * k) = n * ((t / (P * n) * n + (t / P) % n) * k) by ring,
          Nat.add_mul_mod_self_left]
    rw [hm1, hm2]
  · -- a < b, so P * n divides Q
    have hgt : a < b := by omega
    have hpow : Q = (P * n) * n ^ (b - a - 1) := by
      have : b - 1 = (a - 1) + 1 + (b - a - 1) := by omega
      calc Q = n ^ ((a - 1) + 1 + (b - a - 1)) := by rw [← this]
        _ = n ^ (a - 1) * n ^ 1 * n ^ (b - a - 1) := by rw [Nat.pow_add, Nat.pow_add]
        _ = (P * n) * n ^ (b - a - 1) := by simp [P]
    let M := n ^ (b - a - 1)
    have hMpos : 0 < M := Nat.pow_pos (by omega)
    have hdiv_eq : ∀ u : ℕ, u < n →
        (t / (P * n) * (P * n) + u * P + t % P) / Q = t / (P * n) / M := by
      intro u hu
      have hsmall : u * P + t % P < P * n := by nlinarith
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hrew : t / (P * n) * (P * n) + u * P + t % P = (u * P + t % P) + t / (P * n) * (P * n) := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.mul_pos hPpos (by omega)), Nat.div_eq_of_lt hsmall, Nat.zero_add]
    unfold dig
    conv_rhs => rw [ht_decomp]
    rw [hdiv_eq v hv, hdiv_eq (dig n t a) hda]

private lemma eq_of_dig_eq (n : ℕ) (hn : 1 ≤ n) :
    ∀ (r s s' : ℕ), s < n ^ r → s' < n ^ r →
      (∀ a : ℕ, 1 ≤ a → a ≤ r → dig n s a = dig n s' a) → s = s'
  | 0, s, s', hs, hs', _ => by simp at hs hs'; omega
  | r + 1, s, s', hs, hs', hdig => by
    have hmod : s % n = s' % n := by
      have h1 := hdig 1 (by omega) (by omega)
      simpa [dig] using h1
    have hs_div : s / n < n ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact hs
    have hs'_div : s' / n < n ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact hs'
    have hdiv_eq : s / n = s' / n := by
      apply eq_of_dig_eq n hn r (s / n) (s' / n) hs_div hs'_div
      intro a ha1 har
      have hstep := hdig (a + 1) (by omega) (by omega)
      unfold dig at hstep ⊢
      have hpow : n ^ a = n * n ^ (a - 1) := by
        have : a = (a - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [Nat.add_sub_cancel, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hstep
      exact hstep
    have h1 := Nat.div_add_mod s n
    have h2 := Nat.div_add_mod s' n
    rw [← h1, ← h2, hdiv_eq, hmod]

private lemma exists_Z_of_forth {r n n' : ℕ} {Z : ℕ → ℕ → Prop} (hn : 1 ≤ n)
    (hdom : ∀ s t, Z s t → s < n ^ r ∧ t < n' ^ r)
    (hforth : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (hne : ∃ s t, Z s t) :
    ∀ s : ℕ, s < n ^ r → ∃ t : ℕ, Z s t := by
  intro s hs
  have hbuild : ∀ k : ℕ, k ≤ r → ∃ sk tk : ℕ, Z sk tk ∧ ∀ a : ℕ, 1 ≤ a → a ≤ k → dig n sk a = dig n s a := by
    intro k
    induction k with
    | zero =>
      intro _; rcases hne with ⟨s0, t0, h0⟩
      exact ⟨s0, t0, h0, fun a ha1 ha0 => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, tk, hZ, hdig⟩ := ih (by omega)
      have hv : dig n s (k + 1) < n := Nat.mod_lt _ (by omega)
      obtain ⟨w, _, hZ'⟩ := hforth sk tk hZ (k + 1) (dig n s (k + 1)) (by omega) hk hv
      refine ⟨setDig n sk (k + 1) (dig n s (k + 1)), setDig n' tk (k + 1) w, hZ', ?_⟩
      intro a ha1 hak
      by_cases heq : a = k + 1
      · subst heq; exact dig_setDig_self hn hv
      · rw [dig_setDig_ne hn (by omega) ha1 heq hv]; exact hdig a ha1 (by omega)
  obtain ⟨sr, tr, hZr, hdig⟩ := hbuild r (Nat.le_refl r)
  have hsr_lt : sr < n ^ r := (hdom sr tr hZr).1
  have heq : sr = s := eq_of_dig_eq n hn r sr s hsr_lt hs hdig
  exact ⟨tr, heq ▸ hZr⟩

private lemma getRel_append_singleton_bisim {cur cur' : List ℕ} {v v' : ℕ} {Z : ℕ → ℕ → Prop}
    (hlen : cur.length = cur'.length)
    (hcur : ∀ i, 1 ≤ i → i ≤ cur.length → ∀ s t, Z s t → Nat.testBit (getRel cur i) s = Nat.testBit (getRel cur' i) t)
    (hv : ∀ s t, Z s t → Nat.testBit v s = Nat.testBit v' t) :
    ∀ i, 1 ≤ i → i ≤ (cur ++ [v]).length → ∀ s t, Z s t →
      Nat.testBit (getRel (cur ++ [v]) i) s = Nat.testBit (getRel (cur' ++ [v']) i) t := by
  intro i hi1 hi2 s t hZ
  simp only [List.length_append, List.length_singleton] at hi2
  by_cases hlt : i ≤ cur.length
  · have h1 : getRel (cur ++ [v]) i = getRel cur i := by
      unfold getRel; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i - 1 < cur.length)]
    have h2 : getRel (cur' ++ [v']) i = getRel cur' i := by
      unfold getRel; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i - 1 < cur'.length)]
    rw [h1, h2]; exact hcur i hi1 hlt s t hZ
  · have heq : i = cur.length + 1 := by omega
    have h1 : getRel (cur ++ [v]) (cur.length + 1) = v := by
      unfold getRel; simp [List.getD_eq_getElem?_getD]
    have h2 : getRel (cur' ++ [v']) (cur'.length + 1) = v' := by
      unfold getRel; simp [List.getD_eq_getElem?_getD]
    rw [heq, h1, hlen, h2]; exact hv s t hZ

private lemma bisim_evalRule {r n n' m m' d : ℕ} {Z : ℕ → ℕ → Prop}
    (hdom : ∀ s t, Z s t → s < n ^ r ∧ t < n' ^ r)
    (hatom : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig n s a = dig n s b ↔ dig n' t a = dig n' t b) ∧
      adj m (dig n s a) (dig n s b) = adj m' (dig n' t a) (dig n' t b))
    (hforth : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (hback : ∀ s t, Z s t → ∀ a w, 1 ≤ a → a ≤ r → w < n' → ∃ v, v < n ∧ Z (setDig n s a v) (setDig n' t a w))
    (prv prv' cur cur' : List ℕ) (rl : Rule) (j : ℕ)
    (hwf : wfAux r d false j [rl] = true)
    (hprv : ∀ i, 1 ≤ i → i ≤ d → ∀ s t, Z s t → Nat.testBit (getRel prv i) s = Nat.testBit (getRel prv' i) t)
    (hcur : ∀ i, 1 ≤ i → i ≤ j → ∀ s t, Z s t → Nat.testBit (getRel cur i) s = Nat.testBit (getRel cur' i) t) :
    ∀ s t, Z s t →
      Nat.testBit (evalRule n r m prv cur rl) s = Nat.testBit (evalRule n' r m' prv' cur' rl) t := by
  intro s t hZ
  obtain ⟨hs, ht⟩ := hdom s t hZ
  cases rl with
  | E a b =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [evalRule, testBit_maskOf, hs, ht, decide_true, Bool.true_and]
    exact (hatom s t hZ a b hwf.1.1 hwf.1.2 hwf.2.1 hwf.2.2).2
  | eq a b =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [evalRule, testBit_maskOf, hs, ht, decide_true, Bool.true_and]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (hatom s t hZ a b hwf.1.1 hwf.1.2 hwf.2.1 hwf.2.2).1)
  | lt a b =>
    simp [wfAux] at hwf
  | and i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [evalRule, Nat.testBit_and]
    rw [hcur i hwf.1.1 hwf.1.2 s t hZ, hcur k hwf.2.1 hwf.2.2 s t hZ]
  | or i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [evalRule, Nat.testBit_or]
    rw [hcur i hwf.1.1 hwf.1.2 s t hZ, hcur k hwf.2.1 hwf.2.2 s t hZ]
  | not i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hs, ht, decide_true, Bool.true_xor]
    rw [hcur i hwf.1 hwf.2 s t hZ]
  | ex a i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [evalRule, testBit_maskOf, hs, ht, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, htb⟩
      obtain ⟨w, hw, hZ'⟩ := hforth s t hZ a v hwf.1.1 hwf.1.2 hv
      exact ⟨w, hw, (hcur i hwf.2.1 hwf.2.2 _ _ hZ') ▸ htb⟩
    · rintro ⟨w, hw, htb⟩
      obtain ⟨v, hv, hZ'⟩ := hback s t hZ a w hwf.1.1 hwf.1.2 hw
      exact ⟨v, hv, (hcur i hwf.2.1 hwf.2.2 _ _ hZ').symm ▸ htb⟩
  | prev i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hprv i hwf.1 hwf.2 s t hZ

private lemma bisim_foldl {r n n' m m' d : ℕ} {Z : ℕ → ℕ → Prop}
    (hdom : ∀ s t, Z s t → s < n ^ r ∧ t < n' ^ r)
    (hatom : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig n s a = dig n s b ↔ dig n' t a = dig n' t b) ∧
      adj m (dig n s a) (dig n s b) = adj m' (dig n' t a) (dig n' t b))
    (hforth : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (hback : ∀ s t, Z s t → ∀ a w, 1 ≤ a → a ≤ r → w < n' → ∃ v, v < n ∧ Z (setDig n s a v) (setDig n' t a w))
    (prv prv' : List ℕ)
    (hprv : ∀ i, 1 ≤ i → i ≤ d → ∀ s t, Z s t → Nat.testBit (getRel prv i) s = Nat.testBit (getRel prv' i) t) :
    ∀ (rules : List Rule) (cur cur' : List ℕ),
      wfAux r d false cur.length rules = true →
      cur.length = cur'.length →
      (∀ i, 1 ≤ i → i ≤ cur.length → ∀ s t, Z s t → Nat.testBit (getRel cur i) s = Nat.testBit (getRel cur' i) t) →
      ∀ i, 1 ≤ i → i ≤ cur.length + rules.length → ∀ s t, Z s t →
        Nat.testBit (getRel (rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur) i) s =
        Nat.testBit (getRel (rules.foldl (fun c rl => c ++ [evalRule n' r m' prv' c rl]) cur') i) t
  | [], cur, cur', _, _, hcur => fun i hi1 hi2 => hcur i hi1 (by simpa using hi2)
  | rl :: rs, cur, cur', hwf, hlen, hcur => by
    simp only [List.foldl_cons, List.length_cons]
    simp only [wfAux, Bool.and_eq_true] at hwf
    have hwf1 : wfAux r d false cur.length [rl] = true := by simp only [wfAux, Bool.and_true]; exact hwf.1
    have hev := bisim_evalRule hdom hatom hforth hback prv prv' cur cur' rl cur.length hwf1 hprv hcur
    have hnext := getRel_append_singleton_bisim hlen hcur hev
    have hlen' : (cur ++ [evalRule n r m prv cur rl]).length = (cur' ++ [evalRule n' r m' prv' cur' rl]).length := by
      simp [hlen]
    have hwf2 : wfAux r d false (cur ++ [evalRule n r m prv cur rl]).length rs = true := by
      simpa using hwf.2
    have ih := bisim_foldl hdom hatom hforth hback prv prv' hprv rs
      (cur ++ [evalRule n r m prv cur rl]) (cur' ++ [evalRule n' r m' prv' cur' rl]) hwf2 hlen' hnext
    intro i hi1 hi2
    exact ih i hi1 (by simp; omega)

private lemma bisim_main (r n n' m m' : ℕ) (rules : List Rule) (Z : ℕ → ℕ → Prop)
    (hwf : WellFormed r false rules = true)
    (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hdom : ∀ s t, Z s t → s < n ^ r ∧ t < n' ^ r)
    (hatom : ∀ s t, Z s t → ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (dig n s a = dig n s b ↔ dig n' t a = dig n' t b) ∧
      adj m (dig n s a) (dig n s b) = adj m' (dig n' t a) (dig n' t b))
    (hforth : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (hback : ∀ s t, Z s t → ∀ a w, 1 ≤ a → a ≤ r → w < n' → ∃ v, v < n ∧ Z (setDig n s a v) (setDig n' t a w))
    (hne : ∃ s t, Z s t) :
    ∀ k : ℕ,
      (getRel (iter n r m rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n ^ r) - 1 ↔
       getRel (iter n' r m' rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n' ^ r) - 1) := by
  have hwf_p := hwf
  simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hwf_p
  have hL : 1 ≤ rules.length := by rcases hwf_p.1 with ⟨x, hx⟩; exact List.length_pos_of_mem hx
  have hstep : ∀ k : ℕ, ∀ i, 1 ≤ i → i ≤ rules.length → ∀ s t, Z s t →
      Nat.testBit (getRel (iter n r m rules k (rules.map fun _ => 0)) i) s =
      Nat.testBit (getRel (iter n' r m' rules k (rules.map fun _ => 0)) i) t := by
    intro k
    induction k with
    | zero =>
      intro i _ _ s t _
      simp only [iter]
      rw [getRel_map_zero]
      simp
    | succ k ih =>
      have hsucc : ∀ (N M : ℕ) (k : ℕ) (s : List ℕ),
          iter N r M rules (k + 1) s = UniformTemplate.round N r M rules (iter N r M rules k s) := by
        intro N M k
        induction k with
        | zero => intro s; rfl
        | succ k ih2 => intro s; exact ih2 (UniformTemplate.round N r M rules s)
      rw [hsucc n m k, hsucc n' m' k]
      intro i hi1 hi2
      exact bisim_foldl hdom hatom hforth hback _ _ ih rules [] [] hwf_p.2 rfl (fun _ h1 h2 => by simp at h2; omega) i hi1 (by simpa using hi2)
  have hlt1 : ∀ k, getRel (iter n r m rules k (rules.map fun _ => 0)) rules.length < 2 ^ (n ^ r) := by
    intro k
    have hinit : ∀ x ∈ (rules.map fun _ => 0), x < 2 ^ (n ^ r) := by
      intro x hx; simp at hx; rcases hx with ⟨_, _, rfl⟩; exact Nat.two_pow_pos _
    exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m rules k _ hinit) rules.length
  have hlt2 : ∀ k, getRel (iter n' r m' rules k (rules.map fun _ => 0)) rules.length < 2 ^ (n' ^ r) := by
    intro k
    have hinit : ∀ x ∈ (rules.map fun _ => 0), x < 2 ^ (n' ^ r) := by
      intro x hx; simp at hx; rcases hx with ⟨_, _, rfl⟩; exact Nat.two_pow_pos _
    exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n' r m' rules k _ hinit) rules.length
  have hcovL := exists_Z_of_forth hn hdom hforth hne
  have hcovR : ∀ t : ℕ, t < n' ^ r → ∃ s : ℕ, Z s t := by
    have hsym := exists_Z_of_forth (Z := fun t s => Z s t) hn'
      (fun t s h => ⟨(hdom s t h).2, (hdom s t h).1⟩)
      (fun t s h a w ha1 har hw => by
        obtain ⟨v, hv, h'⟩ := hback s t h a w ha1 har hw; exact ⟨v, hv, h'⟩)
      (by rcases hne with ⟨s, t, h⟩; exact ⟨t, s, h⟩)
    exact hsym
  intro k
  rw [eq_two_pow_sub_one_iff (hlt1 k), eq_two_pow_sub_one_iff (hlt2 k)]
  constructor
  · intro hall t ht
    obtain ⟨s, hZ⟩ := hcovR t ht
    rw [← hstep k rules.length hL (Nat.le_refl _) s t hZ]
    exact hall s (hdom s t hZ).1
  · intro hall s hs
    obtain ⟨t, hZ⟩ := hcovL s hs
    rw [hstep k rules.length hL (Nat.le_refl _) s t hZ]
    exact hall t (hdom s t hZ).2

private lemma pairIdx_lt_clique (K u v : ℕ) (hne : u ≠ v) :
    pairIdx u v < K * (K - 1) / 2 ↔ u < K ∧ v < K := by
  unfold pairIdx
  dsimp only
  set lo := min u v
  set hi := max u v
  have hlt : lo < hi := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [lo, hi, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
    · simp [lo, hi, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
  have hhi_lt : u < K ∧ v < K ↔ hi < K := by
    simp [hi, max_lt_iff]
  rw [hhi_lt]
  constructor
  · intro h
    by_contra hge
    have hKhi : K ≤ hi := by omega
    have hmul : K * (K - 1) ≤ hi * (hi - 1) := Nat.mul_le_mul hKhi (by omega)
    have hdiv : K * (K - 1) / 2 ≤ hi * (hi - 1) / 2 := Nat.div_le_div_right hmul
    omega
  · intro hhiK
    have h1 : hi + 1 ≤ K := by omega
    have h2 : hi * (hi - 1) / 2 + hi = (hi + 1) * hi / 2 := by
      have heven : 2 ∣ hi * (hi - 1) := by
        cases hi with
        | zero => simp
        | succ m =>
          have : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
          rw [Nat.add_sub_cancel, this]
          exact Nat.even_mul_succ_self m |>.two_dvd
      have hmul2 : hi * (hi - 1) + 2 * hi = (hi + 1) * hi := by
        cases hi with
        | zero => omega
        | succ m => simp [Nat.add_sub_cancel]; ring
      omega
    have h3 : (hi + 1) * hi / 2 ≤ K * (K - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega))
    omega

private lemma adj_clique (K u v : ℕ) :
    adj (2 ^ (K * (K - 1) / 2) - 1) u v = decide (u ≠ v ∧ u < K ∧ v < K) := by
  unfold adj
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hne : u = v
  · subst hne; simp
  · simp [hne, pairIdx_lt_clique K u v hne]

private lemma clique_forth {r N p q a b : ℕ} (hrp : r ≤ p) (hrq : r ≤ q) (hra : r ≤ a) (hrb : r ≤ b)
    (hsum : p + a = q + b) (hN : N = p + a) (hNpos : 1 ≤ N)
    {s t : ℕ}
    (hs : s < N ^ r) (ht : t < N ^ r)
    (heq : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → (dig N s i = dig N s j ↔ dig N t i = dig N t j))
    (hcl : ∀ i, 1 ≤ i → i ≤ r → (dig N s i < p ↔ dig N t i < q))
    (a0 v : ℕ) (ha1 : 1 ≤ a0) (har : a0 ≤ r) (hv : v < N) :
    ∃ w : ℕ, w < N ∧
      setDig N s a0 v < N ^ r ∧ setDig N t a0 w < N ^ r ∧
      (∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
        (dig N (setDig N s a0 v) i = dig N (setDig N s a0 v) j ↔
         dig N (setDig N t a0 w) i = dig N (setDig N t a0 w) j)) ∧
      (∀ i, 1 ≤ i → i ≤ r → (dig N (setDig N s a0 v) i < p ↔ dig N (setDig N t a0 w) i < q)) := by
  by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ j ≠ a0 ∧ dig N s j = v
  · rcases hex with ⟨j0, hj1, hjr, hjne, hjs⟩
    let w := dig N t j0
    have hw : w < N := Nat.mod_lt _ (by omega)
    refine ⟨w, hw, setDig_lt hNpos hs ha1 har hv, setDig_lt hNpos ht ha1 har hw, ?_, ?_⟩
    · intro i j hi1 hir hj1' hjr'
      by_cases hi : i = a0 <;> by_cases hj : j = a0
      · subst hi; subst hj; simp
      · subst hi
        rw [dig_setDig_self hNpos hv, dig_setDig_ne hNpos ha1 hj1' hj hv,
            dig_setDig_self hNpos hw, dig_setDig_ne hNpos ha1 hj1' hj hw, ← hjs]
        exact heq j0 j hj1 hjr hj1' hjr'
      · subst hj
        rw [dig_setDig_ne hNpos ha1 hi1 hi hv, dig_setDig_self hNpos hv,
            dig_setDig_ne hNpos ha1 hi1 hi hw, dig_setDig_self hNpos hw, ← hjs]
        exact heq i j0 hi1 hir hj1 hjr
      · rw [dig_setDig_ne hNpos ha1 hi1 hi hv, dig_setDig_ne hNpos ha1 hj1' hj hv,
            dig_setDig_ne hNpos ha1 hi1 hi hw, dig_setDig_ne hNpos ha1 hj1' hj hw]
        exact heq i j hi1 hir hj1' hjr'
    · intro i hi1 hir
      by_cases hi : i = a0
      · subst hi
        rw [dig_setDig_self hNpos hv, dig_setDig_self hNpos hw, ← hjs]
        exact hcl j0 hj1 hjr
      · rw [dig_setDig_ne hNpos ha1 hi1 hi hv, dig_setDig_ne hNpos ha1 hi1 hi hw]
        exact hcl i hi1 hir
  · push_neg at hex
    let other : Finset ℕ := (Finset.range r).erase (a0 - 1)
    let used : Finset ℕ := other.image (fun idx => dig N t (idx + 1))
    have hmem_a : a0 - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hcard_other : other.card = r - 1 := by
      rw [Finset.card_erase_of_mem hmem_a, Finset.card_range]
    have hcard_used : used.card ≤ r - 1 := le_trans Finset.card_image_le (le_of_eq hcard_other)
    have hpick : ∃ w : ℕ, w < N ∧ (v < p ↔ w < q) ∧ w ∉ used := by
      by_cases hvp : v < p
      · have hlt : used.card < (Finset.range q).card := by rw [Finset.card_range]; omega
        obtain ⟨w, hw1, hw2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hwq : w < q := Finset.mem_range.mp hw1
        exact ⟨w, by omega, by simp [hvp, hwq], hw2⟩
      · have hlt : used.card < (Finset.Ico q (q + b)).card := by rw [Nat.card_Ico]; omega
        obtain ⟨w, hw1, hw2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hwq : q ≤ w ∧ w < q + b := Finset.mem_Ico.mp hw1
        exact ⟨w, by omega, by simp [hvp, show ¬ w < q by omega], hw2⟩
    rcases hpick with ⟨w, hw, hwcl, hwused⟩
    have hw_ne : ∀ j : ℕ, 1 ≤ j → j ≤ r → j ≠ a0 → dig N t j ≠ w := by
      intro j hj1 hjr hjne heqw
      apply hwused
      apply Finset.mem_image.mpr
      refine ⟨j - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      rw [Nat.sub_add_cancel hj1]; exact heqw
    refine ⟨w, hw, setDig_lt hNpos hs ha1 har hv, setDig_lt hNpos ht ha1 har hw, ?_, ?_⟩
    · intro i j hi1 hir hj1 hjr
      by_cases hi : i = a0 <;> by_cases hj : j = a0
      · subst hi; subst hj; simp
      · subst hi
        rw [dig_setDig_self hNpos hv, dig_setDig_ne hNpos ha1 hj1 hj hv,
            dig_setDig_self hNpos hw, dig_setDig_ne hNpos ha1 hj1 hj hw]
        have h1 : v ≠ dig N s j := Ne.symm (hex j hj1 hjr hj)
        have h2 : w ≠ dig N t j := Ne.symm (hw_ne j hj1 hjr hj)
        simp [h1, h2]
      · subst hj
        rw [dig_setDig_ne hNpos ha1 hi1 hi hv, dig_setDig_self hNpos hv,
            dig_setDig_ne hNpos ha1 hi1 hi hw, dig_setDig_self hNpos hw]
        have h1 : dig N s i ≠ v := hex i hi1 hir hi
        have h2 : dig N t i ≠ w := hw_ne i hi1 hir hi
        simp [h1, h2]
      · rw [dig_setDig_ne hNpos ha1 hi1 hi hv, dig_setDig_ne hNpos ha1 hj1 hj hv,
            dig_setDig_ne hNpos ha1 hi1 hi hw, dig_setDig_ne hNpos ha1 hj1 hj hw]
        exact heq i j hi1 hir hj1 hjr
    · intro i hi1 hir
      by_cases hi : i = a0
      · subst hi
        rw [dig_setDig_self hNpos hv, dig_setDig_self hNpos hw]
        exact hwcl
      · rw [dig_setDig_ne hNpos ha1 hi1 hi hv, dig_setDig_ne hNpos ha1 hi1 hi hw]
        exact hcl i hi1 hir

lemma main_proof :
∀ (r p q a b : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r false rules = true → r ≤ p → r ≤ q → r ≤ a → r ≤ b → p + a = q + b → 1 ≤ p + a →
  PEqualNP.UniformTemplate.answer (p + a) r (2 ^ (p * (p - 1) / 2) - 1) rules = PEqualNP.UniformTemplate.answer (p + a) r (2 ^ (q * (q - 1) / 2) - 1) rules := by
  intro r p q a b rules hwf hrp hrq hra hrb hsum hpos
  let N := p + a
  let m1 := 2 ^ (p * (p - 1) / 2) - 1
  let m2 := 2 ^ (q * (q - 1) / 2) - 1
  let Z : ℕ → ℕ → Prop := fun s t =>
    s < N ^ r ∧ t < N ^ r ∧
    (∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → (dig N s i = dig N s j ↔ dig N t i = dig N t j)) ∧
    (∀ i, 1 ≤ i → i ≤ r → (dig N s i < p ↔ dig N t i < q))
  have hiff := bisim_main r N N m1 m2 rules Z hwf hpos hpos
    (fun s t h => ⟨h.1, h.2.1⟩)
    (fun s t h a1 b1 ha1 har hb1 hbr => by
      refine ⟨h.2.2.1 a1 b1 ha1 har hb1 hbr, ?_⟩
      simp only [m1, m2, adj_clique]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have h1 := h.2.2.1 a1 b1 ha1 har hb1 hbr
      have h2 := h.2.2.2 a1 ha1 har
      have h3 := h.2.2.2 b1 hb1 hbr
      tauto)
    (fun s t h a0 v ha1 har hv => by
      obtain ⟨w, hw, h1, h2, h3, h4⟩ := clique_forth hrp hrq hra hrb hsum rfl hpos h.1 h.2.1 h.2.2.1 h.2.2.2 a0 v ha1 har hv
      exact ⟨w, hw, h1, h2, h3, h4⟩)
    (fun s t h a0 w ha1 har hw => by
      have heq' : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → (dig N t i = dig N t j ↔ dig N s i = dig N s j) :=
        fun i j hi1 hir hj1 hjr => (h.2.2.1 i j hi1 hir hj1 hjr).symm
      have hcl' : ∀ i, 1 ≤ i → i ≤ r → (dig N t i < q ↔ dig N s i < p) :=
        fun i hi1 hir => (h.2.2.2 i hi1 hir).symm
      obtain ⟨v, hv, h1, h2, h3, h4⟩ := clique_forth hrq hrp hrb hra hsum.symm hsum hpos h.2.1 h.1 heq' hcl' a0 w ha1 har hw
      exact ⟨v, hv, h2, h1, fun i j hi1 hir hj1 hjr => (h3 i j hi1 hir hj1 hjr).symm, fun i hi1 hir => (h4 i hi1 hir).symm⟩)
    (by
      refine ⟨0, 0, Nat.pow_pos (by omega), Nat.pow_pos (by omega), fun _ _ _ _ _ _ => Iff.rfl, ?_⟩
      intro i hi1 hir
      simp only [dig, Nat.zero_div, Nat.zero_mod]
      have hp0 : 0 < p := by omega
      have hq0 : 0 < q := by omega
      simp [hp0, hq0])
    (rules.length * N ^ r)
  unfold answer
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact hiff)

end PEqualNP.Outside.L_lib_24970_aux

theorem PEqualNP.Outside.L_lib_24970 :
∀ (r p q a b : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r false rules = true → r ≤ p → r ≤ q → r ≤ a → r ≤ b → p + a = q + b → 1 ≤ p + a →
  PEqualNP.UniformTemplate.answer (p + a) r (2 ^ (p * (p - 1) / 2) - 1) rules = PEqualNP.UniformTemplate.answer (p + a) r (2 ^ (q * (q - 1) / 2) - 1) rules :=
  PEqualNP.Outside.L_lib_24970_aux.main_proof
