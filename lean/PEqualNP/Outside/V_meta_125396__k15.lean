import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125396__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbi : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbi k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbi k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbi k (insert z av))
def vai : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vai u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vai u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vai u (insert z av0) av)
def vgn (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbc (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgn bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vm : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbc bop uop s z s' ∧ vm zs s'
variable {bop uop goal}
theorem vcb {k n : ℕ} {av : Finset α} (h : vbi bop uop goal k av) (hle : k ≤ n) :
    vbi bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vb3 {k : ℕ} {av1 av2 : Finset α} (h : vbi bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbi bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va6 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vai bop uop u av0 av1) (hsub : av2 ⊆ av1) : vai bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vd2 {u m : ℕ} {av0 av : Finset α}
    (hr : vai bop uop u av0 av) (hb : vbi bop uop goal m av) :
    vbi bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vb3 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcd {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av) :
    vai bop uop (u + 1) av0 av := Or.inl h
theorem vcu {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vcv {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vai bop uop u av0 s) (hs : vbc bop uop s z s') :
    vai bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va6 (vcu hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va6 (vcv hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdm {k : ℕ} {av : Finset α} (h : vbi bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vm bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    vbi bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vb3 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vb3 hb hsub⟩)
theorem v8 {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem vbv (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v8 htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def vdr (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgn bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbd : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdr bop uop ls s z s' ∧ vbd z zs s'
variable {bop uop goal}
theorem vp {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbd bop uop goal ls zs s) :
    vm bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbc bop uop s0 z1 s1) (h2 : vbc bop uop s1 z2 s2)
    (hnot : ¬ vdr bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbc bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbc bop uop s0 z2 sm ∧ vbc bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def vef : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vef xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vef xs ys) :
    vef (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vef ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def v3 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbc bop uop s0 z sm ∧ v3 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : v3 bop uop q s1 s2) :
    v3 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vbc bop uop s1 z s2) :
    v3 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vm bop uop goal q s1) :
    vm bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v3 bop uop p s0 s) :
    vai bop uop p.length av0 s := by
  have h0 : vai bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vai bop uop u av0 s1 → v3 bop uop p s1 s2 → vai bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vm bop uop goal ys s') → ¬ vef ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v3 bop uop pfx s0 s →
      vm bop uop goal sfx s →
      vbd bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdr bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, v3 bop uop prev_rev.reverse s0 s_prev ∧ vbc bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v3 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v3 bop uop L s_cur s_prev ∧ vbc bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v3 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v3 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbc bop uop s_cur u sm ∧ v3 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vai bop uop prev_rev.reverse.length av0 s' :=
            va6 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vm bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbi bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbi bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd2 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdm hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vm bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vef ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v3 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdo {k : ℕ} {av0 : Finset ℕ} (h : vbi bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbd bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdm h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vm bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vak {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vgl {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma vy (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma vab (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vep (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def vf (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vdb (x l : ℕ) : vf x l = (x / 64 ^ l) % 64 := by
  unfold vf
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vx (x : ℕ) : vf x 0 = x % 64 := by rw [vdb]; simp
lemma vw (x l : ℕ) : vf x (l + 1) = vf (x / 64) l := by
  rw [vdb, vdb, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vat (x y l : ℕ) : vf (x &&& y) l = vf x l &&& vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbu (x y l : ℕ) : vf (x ||| y) l = vf x l ||| vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb4 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, vf x l + vf y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, vf (x + y) l = vf x l + vf y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [vx] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, vf (x / 64) l + vf (y / 64) l < 64 := fun l hl => by
      simpa [vw] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vx, vx, vx, hmod]
      | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vi : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, vf y l ≤ vf x l) →
    x - y < 64 ^ L ∧ ∀ l < L, vf (x - y) l = vf x l - vf y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [vx] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, vf (y / 64) l ≤ vf (x / 64) l := fun l hl => by
      simpa [vw] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, vf b l ≤ vf a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [vx] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vx, vx, vx, hmod]
    | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vk : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vk L
def v2 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v2 K rest
lemma vae : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vk L = vk L ↔ ∀ l < L, 32 ≤ vf x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vk]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold vk
    have hm : (32 + 64 * vk L) % 64 = 32 := by omega
    have hd : (32 + 64 * vk L) / 64 = vk L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vx]; exact h0
      | succ l => rw [vw]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vx] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbk (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    v2 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (v2 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v2], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v2
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vx]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vw]
        have hdiv : ((32 + K - p.2) + 64 * v2 K rest) / 64 = v2 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vag {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vf5 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma ve8 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma vaw {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vq (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vgh (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vr (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v4 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbf {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vau {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vce {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vq M' av (a &&& M')) (hb : vq M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vq M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vr] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vr]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v4] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vau (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcf {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vq M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vq M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbf hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vg (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vv (M' w : ℕ) : vg M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vg; simp
theorem vaj {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vm (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vq M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vg M' w = true)).card ≤ zs.length ∧
        vbi (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vg M' target = false := by
      cases h : vg M' target
      · rfl
      · rcases (vv M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vg M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, vq M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vg M' w = true)).card ≤
          (rest.filter (fun w => vg M' w = true)).card +
          (if vg M' a = true then 1 else 0) + (if vg M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vg M' w = true))
          (rest.filter (fun w => vg M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vg M' w = true)).card ≤
            (if vg M' a = true then 1 else 0) + (if vg M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vg M' w = true)).card =
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vg M' a = true → vg M' b = true → vg M' z = true := by
        intro hfa hfb
        rw [vv] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vr]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v4]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vg M' a = true ∨ vg M' b = true ∨ vg M' z = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vv M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v4, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v4, h1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v4, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v4, h1, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vg M' a <;> cases hfb : vg M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vg M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vg M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vg M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vce av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : vg M' z = vg M' a := by
        rw [hzeq, Bool.eq_iff_iff, vv, vv, vbf hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vg M' w = true)).card ≤
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vg M' a = true then {a} else ∅)
          (rest.filter (fun w => vg M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vg M' w = true)).card =
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vg M' a = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases (vv M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vcf hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem vdt (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma vdz {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v6 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdt, vdz]
lemma v5 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdt, vdz]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v6, v6, v6]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v6, v6, v6]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v5, v5, v5]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v5, v5, v5]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v6]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v5, v5]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vax (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcn (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vax M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vax, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk
abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem vfd (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbx (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vfa (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgk ls a b s = true := by
  unfold vgk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vfa ls a s = true := by
  unfold vfa; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def v0 (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbm (d : Bool) : v0 d [] = 0 := rfl
theorem vaq (d : Bool) (w : W) (ws : List W) : v0 d (w :: ws) = (wsep d w) ||| v0 d ws := rfl
theorem ven (d : Bool) (l1 l2 : List W) : v0 d (l1 ++ l2) = v0 d l1 ||| v0 d l2 := by
  induction l1 with
  | nil => simp [vbm]
  | cons x xs ih => simp [vaq, ih, Nat.or_assoc]
theorem vcm (d : Bool) (ws : List W) (r : ℕ) :
    (v0 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbm]
  | cons w ws ih => simp [vaq, ih]
def vbr (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (v0 true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def vc9 (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbr m60 ws 0 0) true (Nat.beq (v0 false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def va3 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vd0 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va3 cell z ws = true := by
  unfold va3; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem viu (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vcj (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vda (target : ℕ) (ws : List W) : vcj target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vcj]; rfl
    | cons _ _ => simp [vcj]
def vbo (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vc4 (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem vit (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vc2 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vc9 m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v0 false c) m60))
    chkT
def vkh (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc2 m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vki (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkh m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va3 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vki cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgk ls a.tt b.tt tt)
def vhx (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def vhy (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vkj (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vkk (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkj m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va3 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkk cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfa ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgm (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vcj target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhy cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhy cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v0 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vfn (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcj target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbo target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ => vgm cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb6 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v0 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vc9 m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vf0 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vc2 m60 chkT chkS next ls pz c = (vb6 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vc2 vb6; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v0 false c) m60 <;> cases vc9 m60 c <;> simp
def vbb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va3 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v0 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb6 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb6 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbe (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vap (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vap cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vck (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfa ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va3 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v0 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb6 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vf7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vf7 cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vf6 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v0 false st0.ws) m60 then vap cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vap cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vf7 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdq {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vip (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vki vkh vbb rOfW
  simp only [vfd, brec, viu, vbx, vf0]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va3 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
  · cases vgk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va3 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbe cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vfd, brec, brec, ih, vip, vip]
    simp only [vbe, List.any_append]
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhy cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vap cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhy cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vfd, brec, ih, bInner_eq]
    simp only [vap, List.any_append]
    cases (vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vkk vkj vck
  simp only [vfd, brec, viu, vbx, vf0]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfa ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va3 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdq, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vf7 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vf7, List.any_append]
    cases (vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vf8 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgm cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vcj target st0.ws || (vf6 cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgm vf6
  simp only [vfd, vbx, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v0 false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va8 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v0 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vc9 m60 l else true)
end FastEval
section Soundness
def vdp (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, vf x l ≤ 1 ∧ (vf x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdp w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdp w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdp w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdp w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vac {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdp w.c lanes.length (fun l => vg (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vaw hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbu]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vf5 ha1 hb1
  refine ⟨h1, fun he => (vv _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vaz {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbl {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va7 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [vr, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨vaw ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbu]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vf5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vag ha.hb.1, fun l hl => ?_⟩
    rw [vat]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [v4, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vag ha.ha.1, fun l hl => ?_⟩
    rw [vat]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vaw ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbu]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vf5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vau (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v5]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbf (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbf (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      vf (a.c &&& b.c) l ≤ vf zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vat, vbu]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma vdy (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma v9 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v0 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va7 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va7 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vam {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v0 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v8 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdy M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vaz (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vaz (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vm (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := v8 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdy M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdy M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases vdy M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdy M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdd {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v0 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vab, vab]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va7 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va7 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va7 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbr (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, vab]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v0 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vfd, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vab, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [vab, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [vab, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdd rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [vab, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdd rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbx, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdd rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdd rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vba {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vc9 (2 ^ pairs.length - 1) ws = true := by
  unfold vc9; rw [brec]
  by_cases h0 : Nat.beq (v0 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v8 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vam hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbp {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbo target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vak hnd h
    simp [vbo, vbx, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [vbo, vbx, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq, vy]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq, vab]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vak hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbo, vbx, hx, hae]
lemma vct {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vc4 M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := vbp hnd h h1
    cases ws with
    | nil => simp [vbo] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc4, vbo] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbo] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v8 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [vc4, vbx, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq, vy, vab, vep]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq, vy, vab]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def vl (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => vf w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vl ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vl]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vac hwf_w).2 l hl
    simp only [vl, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vg (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vl at iht; omega
    · have hc0 : vf w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbg (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    vf pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vai (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vq M_l av (w.tt &&& M_l)) ∧
      vf pz l + lb_l + vl ws l = 32 + u + k
lemma va4 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes k pz ws)
    (htr : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vk lanes.length = vk lanes.length := by
  rw [vae lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vq (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vaj hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd2 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vcb hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbe, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbe, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vap cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vap, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vap, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vck cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v0 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vf7 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vf7, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vf7, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma vd3 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vl l1 l = vl l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧
      vf pz0 l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l) := by
  have hac_bl := vac hwf_a
  have hbc_bl := vac hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vag hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vaw (vaw hwf_a.ha.1 hwf_b.ha.1) (vag hwf_a.hb.1)
    · exact vaw (vag hwf_a.ha.1) (vaw hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, vf nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vat, vbu]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, vf (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vat]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve8 h1 h2).1
  have hadd := vb4 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vi lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, vf ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ vf ((pz + (a.c &&& b.c)) - nw.c) l ∧
      vf ((pz + (a.c &&& b.c)) - nw.c) l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : vf (a.c &&& b.c) l ≤ vf nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vq M_l av' (w.tt &&& M_l)) ∧
        vf ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = vf a.c l + vf b.c l + vl r l := by
      rw [vd3 hperm l]; simp only [vl, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vl (nw :: r) l = vf nw.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : vf a.c l = 0 ∧ vf b.c l = 0
    · rcases vce av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcd hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vat, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcu hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vat, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : vf a.c l = 1 ∨ vf b.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v4, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v4, h1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vv _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v4, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v4, h1, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vat] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: b :: r) l = vf b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: a :: r) l = vf a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vi lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: b :: r) l = vf a.c l + vf b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧ vf pz0 l = vf pz l - vf a.c l) := by
  have hac_bl := vac hwf_a
  have hsub0 := vi lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vq M_l av' (w.tt &&& M_l)) ∧
        vf (pz - a.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = vf a.c l + vl r l := by
      rw [vd3 hperm l]; simp only [vl, List.map_cons, List.sum_cons]
    have hsum_nwr : vl (nw :: r) l = vf a.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : vf a.c l = 0
    · rcases vcf (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcd hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcv hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : vf a.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbf (hL_sub _ hmem)]
        rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := vi lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: r) l = vf a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vf2 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes (k + 3) pz ws)
    (hpor : vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vf6 M (2 ^ pairs.length - 1) (vk lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbg avM_fn lanes (k + 2) c.pz c.ws ∧
        vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vp hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vp htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v8 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ vf pz l :=
      (vae lanes.length pz hinv.1).mp (va4 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vk lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb6 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb6; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vba hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vam hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v0 d cws = m60) →
          ∃ c ∈ vap M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbg avM_fn lanes (k + 2) c.pz c.ws ∧
              vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : va3 M z ws = true :=
          vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : vbg avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vae lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vae lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : vf cpz l ≤ vf pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vac hwf_a; have hbc_bl := vac hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ vf pz0 j := by
              intro j hj
              have hq : vf pz0 j + vf nw.c j = vf pz j + vf (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vac hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vi lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vi lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : v0 d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post) = v0 d r := by
          simp [r, ven, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbb M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) r post isOr := by
          unfold vbb
          have hpor' : vgk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vy, vab, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va3 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v0 d r := by
            rw [hbase_cut, vab, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| v0 d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vy, vab, vep] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v0 d r) m60 = true := by simpa [Nat.beq_eq, vaq] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vaq, vaq]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v0 d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vaq, vaq]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v0 d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vap M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vap M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vf6; simp only [vit]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v0 false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vam hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgl hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgh M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vam hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgl hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v9 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgh M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v9 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va3 M z ws = true :=
        vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vfa ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := va4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vae lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vae lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vac hwf_a
          have hsa := vi lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v0 true cws = m60 := v9 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post) = v0 true r := by
        simp [r, ven]
      have hun : ⟨z, cpz, cws⟩ ∈ vck M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v0 true l0)) r post := by
        unfold vck
        have hpor' : vfa ls a.tt (Nat.xor M a.tt) = true := by simpa [vep, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va3 M (Nat.xor M a.tt) ws = true := by simpa [vep, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post)) a.s1 = wsep true nw ||| v0 true r := by
          rw [hbase_cut, vab, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v0 true r) m60 = true := by simpa [Nat.beq_eq, vaq] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vf7 M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vf7 M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vf6; simp only [vit]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbg avM_fn lanes k pz ws →
      vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vfn, vda, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbp hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vct hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgm M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ls pz ws = true
        have hst := vf8 M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vda, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf2 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def var (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * var tt rest
def vas (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vas tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (var tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [var], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold var
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * var tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * var tt rest) / 64 =
            var tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (vas tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vas], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vas
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vas tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vas tt rest) / 64 =
            vas tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma veg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (sumC ws) l = vl ws l ∧ vl ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vl, vdb], by simp [vl]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vac hwf_w
    have hadd := vb4 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change vf (w.c + sumC rest) l = vf w.c l + vl rest l ∧
      vf w.c l + vl rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def ve : ℕ := 68719476735
def vh : ℕ := 11266432053
lemma vgi : ve = 2 ^ NM - 1 := by decide +kernel
lemma vad (r : ℕ) : ve.testBit r = decide (r < NM) := by
  rw [vgi, Nat.testBit_two_pow_sub_one]
def vhw : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdx : List (List Bool) := vhw.map oneRow
def vbs : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbs.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vc1 (M k : ℕ) : Prop := ¬ vbi (bopM M) (uopM M) (vh &&& M) k (avM M)
def vem (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (var w.tt lanes) && Nat.beq w.b (vas w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := var w lanes
  let b := vas w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va9 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va9 xs acc else va9 xs (x :: acc)
lemma vee {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vem M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vem at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vy, vab, vep] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem vaf (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vdt, getD_map_row]
theorem vfc {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vfb {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem ve9 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vhl {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, vaf, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfc h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfb (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfc h)]; exact hi)
  · rw [vfb (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vaf, vfb (by omega)]; rfl
lemma vgj {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& ve = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vh0 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| ve = ve := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vhn (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vci {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfc h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vq ve av (beh W i))
    (g : Gate) (hg : vhn g) :
    ∃ z, (vq ve av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM ve a b) ∨
        (∃ a ∈ av, z ∈ uopM ve a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → ve.testBit r = false := fun r hr => by rw [vad]; simp; omega
  have hmk' : ∀ r, r < NM → ve.testBit r = true := fun r hr => by rw [vad]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨ve, Or.inl (Or.inr (Or.inl rfl)), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨ve, Or.inl (Or.inr (Or.inl rfl)), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨ve ^^^ beh W i, ?_, vci hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : ve ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : ve ^^^ beh W i = ve
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vci hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = ve
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vgj (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vgj (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vci hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = ve
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vh0 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vh0 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨ve ^^^ beh W i, ?_, vci hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : ve ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : ve ^^^ beh W i = ve
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfe (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfe gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfe]
  | cons g gs ih => intro W; show vfe gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vhn g)
    (ht0 : vh ≠ 0) (ht1 : vh ≠ ve) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vq ve av (beh W i)) → ∀ o, beh (vfe gs W) o = vh →
      vbi (bopM ve) (uopM ve) vh gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, vq ve av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vhl hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vq ve (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhl hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vq ve (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhl hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdx.length = NM := by decide +kernel
lemma vis : ∀ w ∈ vdx, w.length = 12 := by decide +kernel
lemma vb5 : vh ≠ 0 ∧ vh ≠ ve ∧ vh &&& ve = vh := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdx i
    Nat.beq x 0 || Nat.beq x ve || (vbs.map (fun u => Nat.land u ve)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhw.map (fun p => (11266432053 : ℕ).testBit (6 * p.1.val + p.2.val))) = vh := by decide +kernel
def vav (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vav i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vav]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vav, if_pos h] using h
    · simp only [vav, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vav, if_pos h] using h.symm
    · simp only [vav, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vav
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vn : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vav i j (vn xs w)
def vcl : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcl xs)
theorem vay (xs : List (Nat × Nat)) (w k : Nat) :
    (vn xs w).testBit k = w.testBit (vcl xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vn xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcl xs).surjective k
  simpa only [vay] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a &&& b) = vn xs a &&& vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ||| b) = vn xs a ||| vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ^^^ b) = vn xs a ^^^ vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vn xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vay]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbi (bopM m) (uopM m) g k s →
    vbi (bopM (vn xs m)) (uopM (vn xs m))
      (vn xs g) k (s.image (vn xs)) := by
  let f := vn xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbh (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (vh &&& M) k (avMA M A)
def vd1 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vd1 xs (am / 2) else vd1 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vd1 vbs am
theorem subRefute_of_all {M k : ℕ} (h : vbh M vbs k) : vc1 M k := h
def vdw (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (vh &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdw M A K []) :
    vbh M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vds (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbj (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vax M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va9 raw []).map (mkW pairs lanes)
def vc8 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vem M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def ved (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vc8 M target ngoal m60 guard binit K lanes inpw A =
      (ved M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vem M (vax M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc3 : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va9 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va9]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va9, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va9, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vdn : ∀ (xs acc : List ℕ), acc.Nodup → (va9 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va9]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va9, if_pos hc]; exact ih acc h
    · rw [va9, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vdc (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbj M target lanes A).map W.tt =
      va9 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vf1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vem M pairs lanes (mkW pairs lanes y) = true := by
  have e : vem M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (var y lanes) (var y lanes) && Nat.beq (vas y lanes) (vas y lanes) &&
      Nat.beq (Nat.lor (var y lanes) (vas y lanes))
        (Nat.lor (var y lanes) (vas y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbw {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbj M target lanes A) :
    ∃ x ∈ A, w = mkW (vax M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbj, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vc3 _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : ved M target ngoal m60 guard binit K lanes = true) :
    vc8 M target ngoal m60 guard binit K lanes (vbj M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdc]; exact vdn _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbw hw
    exact vf1 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbj M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdc]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc3 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbw hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgo : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgo n (Nat.div h 4096)
abbrev vh2 (h : ℕ) : List (ℕ × ℕ) := vgo 96 h

theorem vbn : ∀ (L : List ℕ) (am : ℕ), (vd1 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vd1]
    split_ifs
    · exact (vbn xs (am / 2)).cons₂ x
    · exact (vbn xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbs.map (· &&& ve)).Nodup := by decide +kernel
def viq (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms ve) Ms && !Nat.beq (Nat.land vh Ms) 0 &&
  !Nat.beq (Nat.land vh Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va1 {Ms Ks K m : ℕ} (h : viq Ms Ks K (inpA m) = true) (hL : vbh Ms (inpA m) Ks) :
    vdw ve (inpA m) K (inpA m) := by
  unfold viq at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& ve = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vh &&& Ms ≠ 0 := fun he => by simp [vy, he] at ht0b
  have ht1 : vh &&& Ms ≠ Ms := fun he => by simp [vy, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& ve) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm ve Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vp hpor
  have hinv : ∀ w ∈ S, vq Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := vaj (M := ve) (M' := Ms)
    (target := vh &&& ve) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vg Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& ve)).Sublist (vbs.map (· &&& ve)) :=
      (List.filter_sublist.trans (vbn vbs m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& ve)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vv _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vcb hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vc8 M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbh p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbd (bopM M) (uopM M) (vh &&& M) 0 zs (l.map W.tt).toFinset) :
    vdw M A K req := by
  unfold vc8 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vh &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vax ve vh (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (ved ve vh (Nat.xor ve vh) m60F 0 0 K [] &&
      (((vbj ve vh [] vbs).sublists.filter (va8 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& ve)))) = true)
    (every : ∀ m ∈ masks, vdw ve (inpA m) K (inpA m)) : vbh ve vbs K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbs) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va8 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbj ve vh [] vbs).sublists.filter (va8 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& ve) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbw (hlsub.subset hw)
    have htt : w.tt = y &&& ve := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vy, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vy, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdw ve (inpA a) 14 (inpA a)
def vhz : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhz,root a):vc1 ve 14 :=
 subRefute_of_all (coverTop (masks:=vhz) (by decide +kernel) ha)
theorem refute_core (main_refute:vc1 ve 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vhn g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11266432053 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vq ve (avM ve) (beh vdx i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdx i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdx i = ve
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vis (Nat.le_of_not_lt h))
  have hfin : beh (vfe C.gates vdx) C.output = vh := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdx; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vcb (to_buildM C.gates hF vb5.1 vb5.2.1 12 vdx (avM ve) vis hX_len hinv C.output hfin) hs
  rw [← vb5.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vc1 ve 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (11266432053 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125396__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgn (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgn (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E := by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y := by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ vgn (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vr,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v4,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbf sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vm (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vm (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vm]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=11266432053+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& ve=vh) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgi,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=11266432053 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=11266432053+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vu (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve7 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va5 {M K : ℕ} {A : List ℕ} (h : ve7 Q M A K []) :
    vu Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va2 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vem M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vfn M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcc (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vds M [] l && p l) = L.filter p := by
  have h : (fun l => vds M [] l && p l) = p := by
    funext l; simp [vds]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va5 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcc]; exact hRoots
def vbt (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va2 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbt Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vem M (vax M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdl {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbt Q M target ngoal m60 guard binit K lanes = true) :
    va2 Q M target ngoal m60 guard binit K lanes (vbj M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdc]; exact vdn _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbw hw
    exact vf1 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbj M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdc]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc3 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbw hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbt Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbj M target lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAV (vdl hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbi (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vn (vh2 code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vh2 code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vm (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkg (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vg m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkg d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkg,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vq m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vaj sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vcb hb (by omega))
lemma vao (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:ve &&& Ext d=ve)
    (ok:(inpA a).all (fun w=> f (w &&& ve) &&& ve == w &&& ve)=true)
    (eq: (avMA ve (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA ve (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& ve=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vp tr) hok
 have et:vh &&& ve=vh:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
abbrev veq:=Nat × Nat × List Nat
def viv (M T:Nat) (b:veq):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vu T b.1 b.2.2 b.2.1
def vho (M T:Nat) (b:veq):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vax m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbt T m t (m ^^^ t) q 0 0 k [] &&
 (((vbj m t [] b.2.2).sublists.filter (va8 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vfn m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:veq} (h:vho M T b=true):viv M T b:=by
 simp only [vho,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:veq) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vg b.1)).length)) &&
 words.all (fun x=>vg b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vm (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:veq} (h:viv M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vq b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vv _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vg b.1)).toFinset=xs.toFinset.filter (fun w=>vg b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vg b.1))
  change (xs.filter (vg b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vaj hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vcb hv (by omega))
inductive vaa where
| leaf : veq → vaa
| branch : Nat → vaa → vaa → vaa
def vz (M T:Nat):vaa → Bool
| .leaf b => vho M T b
| .branch _ l r => vz M T l && vz M T r
def vif (x:Nat):vaa → veq
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vif x l else vif x r
lemma goodPick {M T} (t:vaa) (x:Nat) (h:vz M T t=true):viv M T (vif x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vz,Bool.and_eq_true] at h
  simp only [vif];split
  · exact il h.1
  · exact ir h.2
def vja : vaa → List veq
 | .leaf x => [x]
 | .branch _ a b => vja a ++ vja b
def vjb (f: veq → Nat) (l:List veq):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vd4 (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcj target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbo target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgm cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbg avM_fn lanes k pz ws →
      vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vd4, vda, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbp hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vct hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgm M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vp hpor) hle]
        dsimp only
        have hst := vf8 M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vda, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf2 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vd4 f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va5 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vcc]; exact hRoots
theorem vd {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbt Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbj M target lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAVX safe (vdl hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
section
variable {Q:Nat}
end
def ve3 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ve3 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ve3 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ve3 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vg m)).length ∧
 (ws.map W.tt).all (fun x=>vg m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve3 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vfd,vy] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vg m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbx,vg]
   rw [hh,allowedBeq] at h
   cases hf:vg m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def veo (t:vaa) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vif x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vj {M T} {t:vaa} (key:Nat → List W → Nat) (h:vz M T t=true):
 Safe M T (veo t key):=by
 intro k ws zs nd tr hl
 unfold veo
 rw [vfd]
 cases Nat.beq (key k ws) 0
 · let b:=vif (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def vh1 (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vby (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vh1 (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vhm (t:vaa):Nat → List W → Nat:=
 let a:=vja t
 let col:=fun (i:Nat)=>vjb (fun b=>b.2.2.getD i 0) a
 stT (vjb (fun _=>1) a) fun rep=>
 stT (vjb Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vjb (fun b=>b.2.1) a) fun k=>vby rep m p q r s t k
end PEqualNP.Outside.V_meta_125396__k15_aux

namespace PEqualNP.Outside.V_meta_125396__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [15,240,61440,983040,69905,139810,559240]
abbrev vgA2 : List Nat := [15,240,3840,61440,74274,148548,297096]
abbrev vgA3 : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev vgA4 : List Nat := [65551,131312,323584,4369,8738,17476,34952]
abbrev vgA5 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgN6 : Nat := 8390656
abbrev vgN7 : Nat := 4195328
abbrev vgN8 : Nat := 8521760
abbrev vgN9 : Nat := 1048575
abbrev vgNa : Nat := 1065220
abbrev vgNb : Nat := 2097672
abbrev vgNc : Nat := 2097160
abbrev vgNd : Nat := 2130440
abbrev vgNe : Nat := 4456448
abbrev vgNf : Nat := 8390688
abbrev vbq : Nat := 4260864
abbrev vbz : Nat := 1048832
abbrev vb1 : Nat := 4195344
abbrev vb2 : Nat := 5505024
abbrev vb7 : Nat := 4362076416
abbrev vb8 : Nat := 17452499968
abbrev vb9 : Nat := 4194372
abbrev vcg : Nat := 4260880
abbrev vch : Nat := 2181562496
abbrev vcp : Nat := 33554560
abbrev vcq : Nat := 4363124992
abbrev vcr : Nat := 34904999936
abbrev vcs : Nat := 34905131040
abbrev vcx : Nat := 34359738367
abbrev vcy : Nat := 8724152832
abbrev vcz : Nat := 1065216
abbrev vc0 : Nat := 8726249984
abbrev vc5 : Nat := 8650752
abbrev vc6 : Nat := 1048580
abbrev vc7 : Nat := 2105856
abbrev vdf : Nat := 13631488
abbrev vdg : Nat := 4194320
abbrev vdh : Nat := 4457536
abbrev vdi : Nat := 8592032256
abbrev vdj : Nat := 34078720
abbrev vdk : Nat := 33554431
abbrev vdu : Nat := 2181038208
abbrev vdv : Nat := 34078848
abbrev vd5 : Nat := 12845056
abbrev vd6 : Nat := 9223372036854775807
abbrev vd7 : Nat := 17184064528
abbrev vd8 : Nat := 34368129056
abbrev vd9 : Nat := 16515072
abbrev vea : Nat := 67645734912
abbrev vei : Nat := 167774754
abbrev vej : Nat := 17184064512
abbrev vek : Nat := 14646775
abbrev ver : Nat := 12884902656
abbrev ves : Nat := 8589935104
abbrev vet : Nat := 13893632
abbrev veu : Nat := 8589967872
abbrev vev : Nat := 47244640256
abbrev vew : Nat := 1056964608
abbrev vex : Nat := 1090785345
abbrev vey : Nat := 2181570690
abbrev vez : Nat := 4363141380
abbrev ve0 : Nat := 8726282760
abbrev ve1 : Nat := 17452565520
abbrev ve2 : Nat := 68719476799
abbrev vfg : Nat := 68719476735
abbrev vfh : Nat := 33554562
abbrev vfi : Nat := 1152921504606846975
abbrev vfj : Nat := 184549376
abbrev vfk : Nat := 17184130048
abbrev vfl : Nat := 34359740416
abbrev vfo : Nat := 2181038210
abbrev vfp : Nat := 134217736
abbrev vfq : Nat := 4362076164
abbrev vfr : Nat := 2181038082
abbrev vfs : Nat := 18446744073709551615
abbrev vft : Nat := 272629776
abbrev vfu : Nat := 8592065024
abbrev vfv : Nat := 385875968
abbrev vfw : Nat := 69810262081
abbrev vfx : Nat := 1134416758816
abbrev vfy : Nat := 137438957504
abbrev vfz : Nat := 1167157362688
abbrev vf9 : Nat := 4294967295
abbrev vga : Nat := 721420288
abbrev vgb : Nat := 545261568
abbrev vgc : Nat := 272630784
abbrev vgd : Nat := 17184129024
abbrev vge : Nat := 34359871488
abbrev vgf : Nat := 17448305664
abbrev vgt : Nat := 8724152840
abbrev vgu : Nat := 2147483778
abbrev vgv : Nat := 4294967556
abbrev vgw : Nat := 4294967552
abbrev vgx : Nat := 8724152328
abbrev vgy : Nat := 13958643712
abbrev vgz : Nat := 18258137088
abbrev vg0 : Nat := 34368260096
abbrev vg1 : Nat := 139620524162
abbrev vg2 : Nat := 567208379408
abbrev vg3 : Nat := 274878164992
abbrev vg4 : Nat := 550812778496
abbrev vhp : Nat := 8589935112
abbrev vhq : Nat := 4294967300
abbrev vhr : Nat := 47244806912
abbrev vhs : Nat := 4298493440
abbrev vht : Nat := 34896611328
abbrev vig : Nat := 72057594037927935
abbrev vih : Nat := 22548578304
abbrev vii : Nat := 51553242420
abbrev vij : Nat := 31138512896
abbrev vik : Nat := 18014398509481983
abbrev vil : Nat := 279241048324
abbrev vim : Nat := 283604189704
abbrev vin : Nat := 549772328960
abbrev vio : Nat := 274894422016
abbrev viw : Nat := 37479099070394009632
abbrev vjc : Nat := 36028797018963967
abbrev vgFullK : Nat := 14
abbrev veh := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : veh) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vg b.1 w = true)).card)

def vcw (d K : Nat) (A : List Nat) (L : List veh) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v7 {d : Nat} {A : List Nat} {L : List veh}
    (checked : vcw d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcw,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vkg
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vco {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vff (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vax M T (List.range NM)).length-1
  let guard := vk L.length
  let init := v2 K L
  (((vbj M T L A).sublists.filter (va8 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vf3 (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vf6 M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vfn M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vir (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vcj target s.ws) = true)
    (h2 : (L.flatMap (vf6 cell m60 guard (k + 2))).all
      (fun (s : St) => !vd4 f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vd4 f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgm cell target m60 guard (k + 2) (vd4 f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgm cell target m60 guard (k+2) (vd4 f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vf8]
  have hng : vcj target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vf6 cell m60 guard (k + 2) s).any (fun c => vd4 f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vf6 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vde (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vd4 f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve6 (f : veq → Nat) (entries : List veq) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def va0 (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vh1 (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def van (tree : vaa) : Nat → List W → Nat :=
  let a := vja tree
  let col := fun i => ve6 (fun b => b.2.2.getD i 0) a
  stT (ve6 (fun _ => 1) a) fun rep =>
  stT (ve6 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve6 (fun e => e.2.1) a) (va0 rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vb3 trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vo {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p

lemma vbP (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true := by decide +kernel) : V m t a k :=
  vtr code p h
lemma voP {m t k : Nat} {a b : List Nat}
    (p : V m t b k) (h : decide (avMA m a ⊆ avMA m b) = true := by decide +kernel) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vaP {M T K : Nat} {A : List Nat} (m60 guard binit : Nat) (lanes : List (Nat × Nat))
    (hL : ∀ p ∈ lanes, vu T p.1 A (p.2 - 1))
    (hchk : vbt T M T (M ^^^ T) m60 guard binit K lanes = true := by decide +kernel)
    (hRoots : (((vbj M T lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M T (M ^^^ T) m60 guard K s.ls s.pz s.ws) = true := by decide +kernel) :
    V M T A K := by
  have h := va hchk hL hRoots
  simp only [vbt, Bool.and_eq_true, Nat.beq_eq, vy] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htm⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  simpa [V, vu, ← htm] using h
lemma vdP {M T K : Nat} {A : List Nat} {f : Nat → List W → Bool}
    (m60 guard binit : Nat) (lanes : List (Nat × Nat))
    (safe : Safe M T f)
    (hL : ∀ p ∈ lanes, vu T p.1 A (p.2 - 1))
    (hRoots : (((vbj M T lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M T (M ^^^ T) m60 guard K s.ls s.pz s.ws) = true := by decide +kernel)
    (hchk : vbt T M T (M ^^^ T) m60 guard binit K lanes = true := by decide +kernel) :
    V M T A K := by
  have h := vd safe hchk hL hRoots
  simp only [vbt, Bool.and_eq_true, Nat.beq_eq, vy] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htm⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  simpa [V, vu, ← htm] using h

lemma q2:V 37581109440 2147489792 [2240,143360,1073745984,2147491968] 7:=vaP 0x3ffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:V 37590284480 2156402688 [2240,143360,9175040,1074008128,2148016256] 8:=vaP 0x7ffffffff 32 32 [(37581109440,8)] (bc (voP q2) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:V 44034333248 8598329344 [2624,167936,10747904,1074008128,8592065024] 8:=vaP 0xffffffff 32 32 [(44034330624,8)] (bc (vbP 0x4875485cc3ce4905535d6860 q2) vc)
lemma q5:V 45108166698 10746331168 [42,11010048,2148007938,8592031752] 7:=vaP 0xfffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:V 45108341376 10746333184 [2688,172032,11010048,2148016256,8592065024] 8:=vaP 0x7ffffffff 32 32 [(45108169344,8)] (bc (vbP 0x1c22442c6 q5) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:V 46182349504 10746337280 [2752,176128,11272192,1074008128,2148016256,8592065024] 10:=vaP 0xfffffffffffffff 34905131040 35995916385 [(37590284480,9),(44034333248,9),(45108341376,9),(46171077312,9),(46182173376,9),(46182346752,9)] (bc (voP q1) (bc (voP q3) (bc (voP q4) (bc (vbP 0x34748848a7cc54e550792553858860 q3) (bc (vbP 0x34754884c48e4907927d8 q4) (bc (vbP 0x3c754884c48e7927d8 q1) vc))))))
lemma sol2015 : root 2015 := va1 (Ms:=46182349504) (Ks:=10) (by decide +kernel) (voP q0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:V 886050100 343936052 [52,3328,13631488,68157700,272630800] 8:=vaP 0xffffffff 32 32 [(886050048,8)] (bc (vbP 0x20250468650b68c5145967187db85d8de q5) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:V 1022365500 478153780 [60,3840,15728640,68157700,136315400,272630800] 10:=vaP 0x7fffffffffffffff 8521760 9054305 [(886050100,9),(1006636860,9),(749731884,8),(954207744,8)] (bc (voP q7) (bc (vbP 0x28350470658a68c5956d8 q7) (bc (vbP 0xc20c35446c65545556987db85c8de860 q5) (bc (vbP 0x2425446c654b6cc5545967187dc85d8de q5) vc))))
lemma sol2031 : root 2031 := va1 (Ms:=1022365500) (Ks:=10) (by decide +kernel) (voP q6)
lemma q11:V 45108169344 10746333184 [2688,2148008064,8592032256,45097156608] 6:=vaP 0xfffff 0 0 [] vc
lemma q12_b:V 4718615 524309 [18,524291,4718592] 4:=vaP 0xff 0 0 [] vc
lemma q12:V 2336466927634 2336462733328 [18,4718592,137439477762] 4:=vbP 0xa43941 q12_b
lemma q13:V 13045760 8392704 [200704,266240,4259840] 4:=vaP 0xff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q10:V 38177343680 2206730240 [2240,587202560,1090781248,2181562496,37580963840] 8:=vaP 0xfffffffff 133152 145633 [(596379840,7),(36516137088,5),(35995779072,5)] (bc (vbP 0x2475537d985a8de860 q11) (bc (vbP 0x1c22c57d48d78d8960a64 q12) (bc (vbP 0x60d7914927538d779e q13) vc)))
lemma q14:V 835129344 293605376 [200704,17043456,272695296,822083584] 7:=vaP 0xfffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9:V 46903593664 10930882560 [2752,721420288,1090781248,2181562496,8726249984,46170898432] 10:=vaP 0xffffffffffffffff 8521760 9320609 [(38177343680,9),(44722028544,8),(715655808,7),(45108169344,7)] (bc (voP q10) (bc (vbP 0x60d7914927536168d76d979c85d79e8e2 q14) (bc (vbP 0x7da85c8de q11) (bc (voP q11) vc))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:V 51266718656 10997991424 [3008,788529152,1090781248,2181562496,4363124992,8726249984,50465865728] 11:=vaP 0x7ffffffffffffffffffffffff 32 32 [(46903593664,11)] (bc (voP q9) vc)
lemma sol2039 : root 2039 := va1 (Ms:=51266718656) (Ks:=11) (by decide +kernel) (voP q8)
lemma q18:V 60144222264 8598323248 [56,14680064,8592031752,17184063504] 6:=vaP 0xfffff 0 0 [] vc
lemma q19:V 36507363456 2147485696 [2176,139264,2147491968] 4:=vaP 0xff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q17:V 44722196480 8749322240 [167936,10747904,1090785280,8726282240,44023414784] 8:=vaP 0x7ffffffff 133152 145505 [(44722028544,7),(698781696,7),(35995779072,5)] (bc (vbP 0x5448456c655379761885979e89f8e3 q18) (bc (vbP 0x48430560648d4906125936d885989c8de8a2 q18) (bc (vbP 0x4885cc78e8d27998de7df q19) vc)))
lemma q20:V 647651366 109576228 [38,9961472,34086914,68173828,637534208] 7:=vaP 0xfffffffff 0 0 [] vc
lemma q21:V 61083746304 9000976384 [14680064,939524096,8726249472,17452498944] 6:=vaP 0xfffff 0 0 [] vc
def q16_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (798720,3,[266240,786432])) (.leaf (70720,3,[1088,4160]))) (.branch 93 (.leaf (817889280,3,[12582912,272629760])) (.branch 124 (.leaf (570427520,3,[2176,33554560])) (.leaf (4719744,3,[524416,4718592]))))) (.branch 248 (.branch 186 (.leaf (4719744,3,[1152,4195328])) (.branch 217 (.leaf (596379840,5,[2240,17039424,42729600])) (.leaf (306783360,5,[4719744,272696320,301991040])))) (.branch 279 (.leaf (306783360,5,[4719744,34087040,306708480])) (.branch 310 (.leaf (13110400,4,[524416,4195328,13107200])) (.leaf (145600,5,[2240,8320,141440]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q16_o:vz 869219520 327687168 q16_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q16:V 869219520 327687168 [3264,13369344,17043520,34087040,272696320,855638016] 10:=vdP 0xffffffffffffffff 8521760 9320609 [(13581504,9),(852176000,8),(587348160,7),(835129344,7)] (vj (van q16_t) q16_o) (bc (vbP 0x3c754860b6cc60d74e5907917925938545968d76186d979e8df q17) (bc (vbP 0x1c22832c640f59571b q20) (bc (vbP 0x5475885cc6cd70e8528998da89c8dd8a28e3 q21) (bc (vbP 0x54d6d18528938968d98dc8a28e3 q21) vc))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q15:V 937393600 394796032 [3520,14417920,17043520,34087040,68174080,272696320,922746880] 11:=vaP 0x7ffffffffffffffffffffffff 32 32 [(869219520,11)] (bc (voP q16) vc)
lemma sol2043 : root 2043 := va1 (Ms:=937393600) (Ks:=11) (by decide +kernel) (voP q15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q23:V 869216256 327684096 [208896,17043456,34086912,272695296,855638016] 8:=vaP 0xfffffffff 32 32 [(835129344,8)] (bc (voP q14) vc)
lemma q24:V 596520960 59248640 [143360,17043456,34086912,587202560] 6:=vaP 0xfffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q22:V 50175937408 10981214208 [12058624,771751936,2181562496,4363124992,8726249984,49392123904] 10:=vaP 0xffffffffffffffff 8521760 9320609 [(41449687424,9),(47982840576,8),(715655808,7),(45108169344,7)] (bc (vbP 0x30834940c68d50e8115127535d48d781865981a75b7dd8e0 q23) (bc (vbP 0x30940a44c68d8116927538d76986d975b8dc85d81e8e2 q14) (bc (vbP 0x30834a44c6cd54e5527535d475675865975a75c q24) (bc (vbP 0x30834a44c84d54e5528d35d48d68d87d98da85e8e2 q24) vc))))
lemma sol2045 : root 2045 := va1 (Ms:=50175937408) (Ks:=10) (by decide +kernel) (voP q22)
lemma q27:V 851971200 310905856 [13107200,34078848,272630784,838860800] 7:=vaP 0x3ffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q26:V 596520995 59248673 [143360,9175040,17043457,34086914,587202560] 8:=vaP 0x7ffffffff 32 32 [(596377635,8)] (bc (vbP 0x1c12822c6288593719 q27) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q28:V 630607909 92278821 [151552,9699328,17043457,68173828,620756992] 8:=vaP 0x7ffffffff 133152 145635 [(613416996,5),(562298913,5),(8785953,5)] (bc (vbP 0x5025035c55c669469575775895ba5e q12) (bc (vbP 0x414825c55c64d3614757758959a5e q12) (bc (vbP 0x414825c55c64cd592953a58 q12) vc)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q29:V 852176000 310905856 [204800,13107200,34087040,272696320,838860800] 8:=vaP 0xfffffffff 32 32 [(851971200,8)] (bc (voP q27) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q30:V 664535079 126353445 [10223616,17039361,34078722,68157444,654311424] 8:=vaP 0xffffffff 32 32 [(647495718,8)] (bc (vbP 0x1c22832c659571b q27) vc)
lemma q31:V 10383399 8917029 [159744,266241,532482,1064964,10223616] 7:=vaP 0xfffffffff 0 0 [] vc
def q25_t:vaa:=(.branch 93 (.branch 31 (.leaf (570425378,3,[34,33554434])) (.branch 62 (.leaf (587202595,4,[16777217,33554434,587202560])) (.leaf (562434081,5,[135201,8785920,17043457])))) (.branch 155 (.branch 124 (.leaf (562298880,3,[8650752,17039360])) (.leaf (613416960,3,[68157440,603979776]))) (.branch 186 (.leaf (8785953,5,[266241,8650752,8785920])) (.leaf (562298913,4,[8650752,17039361,553648128])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q25_o:vz 664694823 126357541 q25_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q25:V 664694823 126357541 [159744,10223616,17043457,34086914,68173828,654311424] 10:=vdP 0x7fffffffffffffff 545392672 579213409 [(596520995,9),(630607909,9),(647651366,9),(664535079,9),(10383399,8)] (vj (van q25_t) q25_o) (bc (voP q26) (bc (voP q28) (bc (vbP 0x1c22832c640f59571b q29) (bc (voP q30) (bc (voP q31) vc)))))
lemma sol2046 : root 2046 := va1 (Ms:=664694823) (Ks:=10) (by decide +kernel) (voP q25)
lemma q33_b:V 851971203 310905856 [13107201,34078848,272630784,545261568,838860802] 7:=vaP 0x3fffffff 0 0 [] vc
lemma q33:V 825485692032 310905856 [34078848,272630784,545261568,274891014144,550594674688] 7:=vbP 0x9c2981 q33_b
lemma q34_b:V 698613803 159383585 [41,10747904,17039363,136314888,687865856] 6:=vaP 0x1ffffff 0 0 [] vc
lemma q34:V 69418090537 159383585 [41,10747904,136314888,687865856,68736516097] 6:=vbP 0x902 q34_b
def q32_t:vaa:=(.branch 31 (.leaf (671088680,3,[134217736,671088640])) (.branch 62 (.leaf (681574400,3,[136314880,671088640])) (.leaf (715653178,5,[11010048,34078778,170393626,704643072]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q32_o:vz 732692543 193462305 q32_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q32_b:V 732692543 193462305 [43,11272192,17039365,34078738,136314888,721420288] 9:=vdP 0x1ffffffffffff 133152 141473 [(596377655,8),(715653178,7),(698613805,7)] (vj (van q32_t) q32_o) (bc (vbP 0x1c12822c358570674870b5cc9936547176589d99da75d99e q33) (bc (vbP 0x4c14c25444855c64d361465991a q34) (bc (vbP 0x903 q34) vc)))
lemma q32:V 206891122731 193462305 [43,11272192,136314888,721420288,68736516097,137473032194] 9:=vbP 0x945903 q32_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047:root 2047:=vao 2047 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(206891122731,193462305,9),(2405181688035,206158432289,7),(2405181831360,137438959616,7),(2405768888355,2336512540705,7),(3368076446784,2268027948032,7),(2442762651840,70866962432,7),(2405778063360,2267801976832,7),(2405769033920,2405232023552,8)]) (by decide +kernel) (bc (voP q32) (bc (vbP 0xc11c49464c75485cc554918960922a64965 q5) (bc (vbP 0x91f960a64 q2) (bc (vbP 0x1c12822c67482cba4c654a5795865975d91ea65 q27) (bc (vbP 0x1c77482cba4c61475791871aa5da1ea25 q27) (bc (vbP 0x1c77cd78e8d295f920a64 q2) (bc (vbP 0x7485cba4c75361475791891991d95ea65 q27) (bc (vbP 0x901943a46907948a4c38e913955a5891a91b965a66 q28) vc)))))))))
lemma q37:V 41886314496 2156400640 [10223616,1074008064,2148016128,4296032256,41875931136] 7:=vaP 0xffffffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q36:V 61218229881 8598326321 [57,3648,14942208,1074004033,8592032264,34368129056] 9:=vaP 0x7fffffffffffffff 133152 141473 [(61218229824,8),(26843547225,7),(60144222264,7)] (bc (vbP 0x30734a38b44c84d8ce78f8928d389485589685779889f8a08e18a28e3 q37) (bc (vbP 0x14114554758a5cb5968df8e3 q18) (bc (vbP 0x6c47057466d66d785875c85d8de8e3 q21) vc)))
lemma q39:V 48330362880 8598327296 [11796480,1074008064,8592064512,34368258048,48318382080] 6:=vaP 0x7ffffff 0 0 [] vc
def q38_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (92,3,[12,24])) (.leaf (36870,3,[32772,36864]))) (.branch 93 (.leaf (10649732,4,[163840,2129924,10485760])) (.leaf (6656070,4,[98372,102400,2129924])))) (.branch 186 (.branch 155 (.leaf (14680316,5,[56,8388792,12583152,14680064])) (.leaf (14680316,5,[56,2097164,6291524,14680064]))) (.branch 217 (.leaf (6389852,5,[98328,2129932,6291480])) (.leaf (229628,5,[56,229536,229548])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q38_o:vz 15175935 8392757 q38_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q38_b:V 15175935 8392757 [57,233472,266243,2129932,8519840,14942208] 9:=vdP 0xfffffffffffffff 133152 141474 [(14680316,7),(102495,7),(15175878,7)] (vj (van q38_t) q38_o) (bc (vbP 0x6c37047458468878c87167176d885c85d8de8e28e3 q21) (bc (vbP 0x5415825c36c470574784d8908d16d689785d89e8e3 q21) (bc (vbP 0x38250378780850d78f8108517928138557968d78588e1 q39) vc)))
lemma q38:V 61218459705 8598327345 [57,233472,14942208,1074008065,8592064520,34368258080] 9:=vbP 0x8c8887843782 q38_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q41:V 41876093376 2147489792 [2496,159744,1073745984,2147491968,4294983936] 8:=vaP 0x7ffffff 32 32 [(37581109440,8)] (bc (voP q2) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q40:V 61218463296 8598330368 [3648,233472,14942208,1074008128,8592065024,34368260096] 9:=vaP 0x7fffffffffffff 32 32 [(26850203200,9)] (bc (vbP 0x3c724854954b84c3ce48f8508517927967d785f8608618e3 q41) vc)
def q42_t:vaa:=(.branch 31 (.leaf (8785920,3,[266240,8650752])) (.branch 62 (.leaf (137280,3,[2112,4160])) (.leaf (9318400,5,[532480,798720,9175040]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42_o:vz 9320647 8919042 q42_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42_b:V 9320647 8919042 [7,2240,266305,532610,9175040] 8:=vdP 0x7ffffffff 0 0 [] (vj (van q42_t) q42_o) vc
lemma q42:V 37590284480 2156402688 [2240,9175040,1074008128,2148016256,37580963840] 8:=vbP 0x8c37c2781 q42_b
lemma q43:V 30072112924 8589935636 [28,1792,7340032,4296016132,8592032264] 7:=vaP 0xffffffff 0 0 [] vc
lemma q44:V 26850201625 8589938705 [25,102400,6553600,1074008065,8592064520] 7:=vaP 0xffffffff 0 0 [] vc
def q35_t:vaa:=(.branch 186 (.branch 93 (.branch 31 (.leaf (156,3,[12,24])) (.branch 62 (.leaf (156,3,[24,144])) (.leaf (2359311,3,[9,2359299])))) (.branch 124 (.leaf (229820,5,[56,229664,229676])) (.branch 155 (.leaf (1692,5,[24,156,524])) (.leaf (6555359,5,[25,1168,6555203]))))) (.branch 279 (.branch 217 (.leaf (6553759,5,[25,6553603,6553615])) (.branch 248 (.leaf (2820,3,[2304,2560])) (.leaf (6656159,5,[25,102544,6557699])))) (.branch 310 (.leaf (303,5,[3,15,41])) (.branch 341 (.leaf (1734,5,[66,1218,1600])) (.leaf (300,3,[12,40]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35_o:vz 15179775 8395829 q35_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35_b:V 15179775 8395829 [57,3648,233472,266307,2130444,8522016,14942208] 11:=vdP 0xffffffffffffffffffffffff 34905131040 38177216609 [(14946303,10),(15176127,10),(15179718,10),(104159,9),(6555359,8),(14909884,8)] (vj (van q35_t) q35_o) (bc (vbP 0x7828438888c9 q36) (bc (vbP 0x7828438888c9 q38) (bc (vbP 0x7828438888c9 q40) (bc (vbP 0x2c13424434844c52472485ca78b78c44d7d08d15d27947987df q42) (bc (vbP 0x2015022038078488098938958a18a2 q43) (bc (vbP 0x1411433064887895cd5505918528538988a2 q44) vc))))))
lemma q35:V 61218463353 8598330417 [57,3648,233472,14942208,1074008129,8592065032,34368260128] 11:=vbP 0x8c9888843782 q35_b
lemma sol3039 : root 3039 := va1 (Ms:=61218463353) (Ks:=11) (by decide +kernel) (voP q35)
def q47_t:vaa:=(.branch 31 (.leaf (817889280,3,[12582912,545259520])) (.leaf (306708498,5,[18,4718610,34078722])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q47_o:vz 988282938 445120560 q47_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q47:V 988282938 445120560 [58,15204352,34078722,136314888,545259552] 8:=vdP 0x7ffffffff 0 0 [] (vj (van q47_t) q47_o) vc
lemma q49:V 53700201600 2156399616 [3200,2148008064,17184064512,53687091200] 6:=vaP 0xfffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q48:V 62292233856 10746334208 [3712,2148008064,8592032256,17184064512,62277025792] 8:=vaP 0xfffffffff 133152 145505 [(53700201600,7),(45108169344,7),(60144222208,5)] (bc (voP q49) (bc (voP q11) (bc (vbP 0x84d8918d25538568a28e3 q13) vc)))
def q46_t:vaa:=(.branch 62 (.branch 31 (.leaf (851968000,4,[13107200,34078720,545259520])) (.leaf (4718610,3,[524290,4718592]))) (.branch 93 (.leaf (301989971,5,[18,83,33554435])) (.branch 124 (.leaf (301989971,4,[18,65,33554435])) (.leaf (306708563,5,[4718610,34078723,306708480])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q46_o:vz 988283135 445120565 q46_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q46_b:V 988283135 445120565 [58,197,15204352,34078723,136314892,545259680] 10:=vdP 0x7fffffffffffffff 545392672 595990625 [(988282938,9),(443023455,9),(851968243,9),(954204412,9),(838861043,7)] (vj (van q46_t) q46_o) (bc (vbP 0x0 q47) (bc (vbP 0x6411426c33043857064474cd54f5927137147157165d77186596db75d q28) (bc (vbP 0x64174230570634744864d44e753714757658719 q26) (bc (vbP 0x2432842c54c67c728854a54b6cc6d45967d771885c89d8de8608a2 q48) (bc (vbP 0x2812c24c55865c72c858b4cc6547577187da89d8de8e08e3 q49) vc)))))
lemma q46:V 63265308730 11182538800 [58,15204352,2181562370,8726249480,34904997920,62277025792] 10:=vbP 0x8c88878437c1 q46_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q45:V 63265546298 11182538800 [58,237568,15204352,2181570562,8726282248,34905128992,62277025792] 11:=vaP 0x7ffffffffffffffffffffffff 32 32 [(63265308730,11)] (bc (voP q46) vc)
lemma sol3055 : root 3055 := va1 (Ms:=63265546298) (Ks:=11) (by decide +kernel) (voP q45)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q52:V 15711936 8920064 [3776,241664,266304,532608,2130432,8521728] 9:=vaP 0x3ffffffffffff 32 32 [(13581504,9)] (bc (vbP 0x34778b4cc7d14928d77df q1) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q51:V 1005567680 461904896 [3776,241664,17043520,34087040,136348160,545392640,989855744] 10:=vaP 0x7ffffffffffffffffffffffff 32 32 [(15711936,10)] (bc (voP q52) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q54:V 25082033600 2533364736 [1472,94208,385875968,1090523200,2181046400,4362092800] 9:=vaP 0x7fffffffffffffff 32 32 [(24696157632,9)] (bc (vbP 0x2cb4518e3 q41) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q53:V 29451204288 11190932480 [1728,110592,452984832,1090785344,2181570688,8726282752,28991029248] 10:=vaP 0x7ffffffffffffffffffffffff 32 32 [(460175040,10)] (bc (vbP 0x2493cf6937947d68176db89c89f8a08a1 q54) vc)
def q57_t:vaa:=(.branch 31 (.leaf (1158,3,[130,1152])) (.branch 62 (.leaf (70720,3,[1088,4160])) (.leaf (70720,3,[4160,69632]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q57_o:vz 318846151 318772226 q57_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q57_b:V 318846151 318772226 [1216,77824,16781377,33562754,318767104] 8:=vdP 0xfffffffff 0 0 [] (vj (van q57_t) q57_o) vc
lemma q57:V 20719940800 2466255872 [1216,77824,318767104,1090523200,2181046400] 8:=vbP 0x8837c2781 q57_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q56:V 869219520 327687168 [3264,208896,17043520,34087040,545392640,855638016] 9:=vaP 0xffffffffffffffff 32 32 [(323826880,9)] (bc (vbP 0x7937d4897 q57) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q55:V 55630052544 2475170816 [3264,208896,855638016,1090785344,2181570688,34905131008,54760833024] 10:=vaP 0x7ffffffffffffffffffffffff 32 32 [(869219520,10)] (bc (voP q56) vc)
lemma q61:V 13048896 8395776 [3136,200704,266304,8521728] 5:=vaP 0xfffff 0 0 [] vc
lemma q62:V 603982116 67110948 [36,2304,67109124] 4:=vaP 0xff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q60:V 62292233856 10746334208 [3712,2148008064,8592032256,34368129024,62277025792] 8:=vaP 0xfffffffff 133152 145569 [(27924104832,7),(60144225792,6),(13110400,5)] (bc (vbP 0x5c86ca70b7545d66d77187dc85d89e8e08a2 q21) (bc (vbP 0x24784d8918d25538568a28e3 q61) (bc (vbP 0x2c35c62c82c95cb4cc69775875b q62) vc)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q59:V 971480640 427826176 [3648,233472,17043520,136348160,545392640,956301312] 9:=vaP 0x7fffffffffffffff 32 32 [(835132480,9)] (bc (vbP 0x1c774844a5cb44d4d15527d371471685989d8de8608a2 q60) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q58:V 62174764608 9017760768 [3648,233472,956301312,1090785344,8726282752,34905131008,61203283968] 10:=vaP 0xffffffffffffffffffffffff 32 32 [(971480640,10)] (bc (voP q59) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q64:V 63366237888 10746334208 [3776,1074004032,2148008064,8592032256,34368129024,63350767616] 9:=vaP 0x3fffffffffffff 32 32 [(62292233856,9)] (bc (voP q60) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q63:V 63265549952 11182541824 [3712,237568,973078528,2181570688,8726282752,34905131008,62277025792] 10:=vaP 0x7ffffffffffffffffffffffff 32 32 [(61083979264,10)] (bc (vbP 0x4477488ca5cb45075149275371489671c79d7de7df q64) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q65:V 63366479552 10746338304 [3776,241664,1074008128,2148016256,8592065024,34368260096,63350767616] 10:=vaP 0x7ffffffffffffffffffffff 32 32 [(15711936,10)] (bc (voP q52) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q66:V 64356093632 11199319040 [3776,989855744,1090781248,2181562496,8726249984,34904999936,63350767616] 10:=vaP 0xfffffffffffffffffffffffff 32 32 [(62174531136,10)] (bc (vbP 0x24784d7908918d25536d985f q59) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q67:V 64356331520 11199320064 [241664,989855744,1090785280,2181570560,8726282240,34905128960,63350767616] 10:=vaP 0x7ffffffffffffffffffffffff 32 32 [(62174760960,10)] (bc (vbP 0x6017447056c64507938d689785875c q38) vc)
def q50_t:vaa:=(.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (817889280,3,[545259520,805306368])) (.branch 62 (.leaf (13048896,4,[200704,266304,8522816])) (.leaf (13581451,6,[208896,266251,532610,8522880])))) (.branch 155 (.branch 124 (.leaf (4981963,5,[262219,263371,524418])) (.leaf (852439065,6,[208896,266265,545390608,839393280]))) (.branch 186 (.leaf (988520448,6,[34086912,136552448,545390592,973078528])) (.leaf (15314078,6,[30,532610,2203652,8391824]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (954437120,5,[136544768,681807360,939524096])) (.leaf (13048896,4,[200704,266304,4526080]))) (.branch 310 (.leaf (988520448,6,[170631168,681811968,973078528])) (.leaf (13045785,4,[200704,266265,8519696])))) (.branch 403 (.branch 372 (.leaf (332348480,6,[208896,8522816,17043520,319299584])) (.leaf (834928665,5,[17039385,562298905,822083584]))) (.branch 434 (.leaf (319565824,3,[12288,319299584])) (.leaf (323826880,6,[1216,77824,4260864,319299712])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (13315200,5,[204800,532608,4792320])) (.branch 527 (.leaf (988524160,6,[34087040,136552960,306708480,973078528])) (.leaf (8654429,3,[516,262237])))) (.branch 620 (.branch 589 (.leaf (4719744,3,[1152,524416])) (.leaf (988286622,6,[30,12586008,545263248,973602946]))) (.branch 651 (.leaf (681807360,3,[136544768,671088640])) (.leaf (13048921,4,[200704,8522832,12782592]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (817889280,3,[272629760,805306368])) (.leaf (988286622,5,[12586008,545263248,973602974]))) (.branch 775 (.leaf (817892352,5,[545261568,805306368,817889280])) (.leaf (460064463,6,[1728,4457545,17039439,453509250])))) (.branch 868 (.branch 837 (.leaf (13048896,5,[3136,200704,266304,8521728])) (.leaf (852172800,5,[204800,12779520,545390592]))) (.branch 899 (.leaf (323826880,6,[1216,77824,4527168,319566016])) (.leaf (988286622,6,[30,14683676,136315396,443023374])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q50_o:vz 1005567711 461904902 q50_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q50_b:V 1005567711 461904902 [31,3776,241664,17043521,34087042,136348164,545392656,989855744] 12:=vdP 0x3ffffffffffffffffffffffffffffffffffffff 142971416741920 147439273515105 [(1005567680,11),(460175055,11),(869219547,11),(971480669,11),(988524190,11),(15711967,11),(1005326047,11),(1005563935,11)] (vj (van q50_t) q50_o) (bc (vbP 0x0 q51) (bc (vbP 0x7817c2843884 q53) (bc (vbP 0x7817c28848c5 q55) (bc (vbP 0x7818438848c5 q58) (bc (vbP 0x7c28438848c5 q63) (bc (vbP 0x7817c28438848c5 q65) (bc (vbP 0x7817c28438848c5 q66) (bc (vbP 0x7817c28438848c5 q67) vc))))))))
lemma q50:V 64356335296 11199323136 [3776,241664,989855744,1090785344,2181570688,8726282752,34905131008,63350767616] 12:=vbP 0x8c58848437c2781 q50_b
lemma sol3063 : root 3063 := va1 (Ms:=64356335296) (Ks:=12) (by decide +kernel) (voP q50)
def q68_t:vaa:=(.branch 93 (.branch 31 (.leaf (12291,3,[3,4097])) (.branch 62 (.leaf (1548,3,[516,1536])) (.leaf (5059712,5,[1152,266240,532608,4980736])))) (.branch 155 (.branch 124 (.leaf (103949,5,[13,1536,4097,33284])) (.leaf (36869,3,[5,4097]))) (.branch 186 (.leaf (5059712,4,[267392,532608,4980736])) (.leaf (6817408,4,[1664,524416,2097664])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q68_o:vz 7190223 529414 q68_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q68_b:V 7190223 529414 [15,1728,266305,532610,2130436,7077888] 10:=vdP 0x7fffffffffffff 133152 141409 [(7190208,9),(6657613,9),(79051,8)] (vj (van q68_t) q68_o) (bc (vbP 0x1c72492cb4cd48e54f5504515927937d48168d7 q41) (bc (vbP 0x1c12032c41c748934a38b30c48d54f4507917d38168d77df8208e1 q41) (bc (vbP 0x2c14427841c77cb7cc44d7ce8d17927df q2) vc)))
lemma q68:V 28998219456 10737947648 [1728,7077888,1074008128,2148016256,8592065024,28991029248] 10:=vbP 0x8848437c2781 q68_b
lemma sol3067 : root 3067 := va1 (Ms:=28998219456) (Ks:=10) (by decide +kernel) (voP q68)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q71:V 63265308672 11182538752 [973078528,2181562368,8726249472,17452498944,62277025792] 8:=vaP 0x7ffffffff 32 32 [(61083746304,8)] (bc (vbP 0x70d8915927537168d76d989c85d85e8e28e3 q14) vc)
def q72_t:vaa:=(.branch 31 (.leaf (603982080,3,[67109120,603979776])) (.leaf (13110400,5,[4195328,4719744,13107200])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q72_o:vz 920128896 378014720 q72_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q72:V 920128896 378014720 [14155776,34078848,68157696,272630784,905969664] 8:=vdP 0x7ffffffff 0 0 [] (vj (van q72_t) q72_o) vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q73:V 62292233856 10746334208 [15204352,2148008064,8592032256,34368129024,62277025792] 8:=vaP 0xfffffffff 32 32 [(27924104832,8)] (bc (vbP 0x30840a44b4cd5515924d35d65d77d985d89e q14) vc)
lemma q74:V 45812812416 10914105344 [2688,704643072,2181562496,8726249984,45097156608] 7:=vaP 0x7ffffffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q70:V 63265312384 11182541824 [15204352,973078528,2181562496,8726249984,34904999936,62277025792] 10:=vaP 0x7fffffffffffffff 34905131040 37069658209 [(988286592,9),(28360312448,9),(54539062400,9),(61083749888,9),(62292233856,9),(63250108032,8)] (bc (vbP 0x70158228670858a30c6cd54e5927535d46d86596da75c75d q26) (bc (vbP 0x5c874a8cb7148968d87dc8de q71) (bc (vbP 0x58888970b70c5d48d575771871a7db8a08e3 q72) (bc (vbP 0x7488ca5cb71489675c7de q48) (bc (voP q73) (bc (vbP 0x7488ca4cb7148967187dc89d q74) vc))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q69:V 67628437376 11249650688 [16252928,1040187392,2181562496,4363124992,8726249984,34904999936,66571993088] 11:=vaP 0xfffffffffffffffffffffffff 32 32 [(63265312384,11)] (bc (voP q70) vc)
lemma sol3069 : root 3069 := va1 (Ms:=67628437376) (Ks:=11) (by decide +kernel) (voP q69)
lemma sol3070 : root 3070 := va1 (Ms:=63265308730) (Ks:=10) (by decide +kernel) (vbP 0x1c22442852c6 q70)
lemma q75_b:V 5059779 529411 [1216,77824,266305,532610,4980736] 8:=vaP 0x3fffffff 0 0 [] vc
lemma q75:V 206163489984 206158959616 [1216,77824,4980736,68719743040,137439486080] 8:=vbP 0x942901 q75_b
def q76_t:vaa:=(.branch 62 (.branch 31 (.leaf (60,3,[12,36])) (.leaf (51,3,[3,18]))) (.branch 93 (.leaf (6815936,3,[2097152,2621504,6815744])) (.branch 124 (.leaf (188,5,[12,24,60])) (.leaf (4718835,5,[18,33,524387,4718659])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q76_o:vz 6815999 524501 q76_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q76_b:V 6815999 524501 [26,37,524355,2097164,6815744] 8:=vdP 0x3fffffff 2080 2275 [(243,5),(4718802,5)] (vj (van q76_t) q76_o) (bc (vbP 0x4c1586947a48 q12) (bc (vbP 0x947a48 q12) vc))
lemma q76:V 2364386312218 2347200151568 [26,6815744,8592031752,27917287424,139586961410] 8:=vbP 0xa489478868437c1 q76_b
lemma q79:V 63366475776 10746335232 [241664,1074008064,2148016128,8592064512,34368258048,63350767616] 8:=vaP 0x3ffffffffffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q78_b:V 7192575 529425 [27,1728,110592,266309,532642,2130696,7077888] 9:=vaP 0x7ffffffffffffffffff 32 32 [(5061879,9)] (bc (vbP 0x3c14425435c57867c784888b8cc4cd44e4507918525935d47968d78988df8608a28e3 q79) vc)
lemma q78:V 2954944689883 529425 [27,1728,110592,7077888,68719743041,137439486082,549757944328] 9:=vbP 0xa4c9c9946903 q78_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q80_b:V 28998111231 10737943569 [27,1728,7077888,1074004037,2148008098,8592032520,28991029248] 9:=vaP 0xfffffffffffffffffffff 0 0 [] vc
lemma q80:V 2983935608539 10737943569 [27,1728,7077888,28991029248,69793480769,139586961538,558347846152] 9:=vbP 0xa4c9c9946903 q80_b
def q81_t:vaa:=(.branch 62 (.branch 31 (.leaf (81136,4,[1216,4176,77984])) (.leaf (3323,4,[91,162,1216]))) (.branch 93 (.leaf (1162,3,[10,130])) (.leaf (70720,3,[4160,69632]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q81_o:vz 7192575 529414 q81_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q81_b:V 7192575 529414 [15,1728,110592,266321,532642,2130692,7077888] 9:=vdP 0x7ffffffffffffffffff 0 0 [] (vj (van q81_t) q81_o) vc
lemma q81:V 2983935719104 10737947648 [1728,110592,7077888,28991029248,69793484864,139586969728,558347878912] 9:=vbP 0xa4c9c99469058848437c2781 q81_b
lemma q82_b:V 28998217983 10737946641 [27,110592,7077888,1074008069,2148016162,8592064584,28991029248] 8:=vaP 0xfffffffffffffffffffff 0 0 [] vc
lemma q82:V 2983935717403 10737946641 [27,110592,7077888,28991029248,69793484801,139586969602,558347878408] 8:=vbP 0xa489c7946903 q82_b
lemma q83_b:V 27924104895 10737943568 [26,1664,6815744,2148008067,8592032268,27917287424] 7:=vaP 0x3ffffffffffff 0 0 [] vc
lemma q83:V 2914142127770 10737943568 [26,1664,6815744,27917287424,139586961538,558347846152] 7:=vbP 0xa469c3941 q83_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q77_b:V 28998221823 10737947665 [27,1728,110592,7077888,1074008133,2148016290,8592065288,28991029248] 11:=vaP 0x7fffffffffffffffffffffffffffff 2233928386592 2442268383329 [(7192575,10),(28998111231,10),(28998221796,10),(28998220095,9),(20401175799,9),(26843651933,9),(27924107194,8)] (bc (vbP 0x9039469c9a4c q78) (bc (vbP 0x9039469c9a4c q80) (bc (vbP 0x9039469c9a4c q81) (bc (vbP 0x9039469c9a4c q82) (bc (vbP 0x3c14424834c55465875c884b8cc7cd44e4505515d28938d7858860 q79) (bc (vbP 0x3414434844c55475895ca7cb8cc84d48e5915d28935968d77d88a0 q79) (bc (vbP 0x9469c9a4c q83) vc)))))))
lemma q77:V 2983935719131 10737947665 [27,1728,110592,7077888,28991029248,69793484865,139586969730,558347878920] 11:=vbP 0xa4c9c9946903 q77_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=vao 3071 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(206163489984,206158959616,8),(2405181764800,137438958592,7),(2405186667712,68720002048,7),(3436825804800,3298845786112,7),(3489674035200,2201179652096,7),(2364386312218,2347200151568,8),(2542620726592,274877912064,7),(2817498650201,549755819025,8),(2983935719131,10737947665,11)]) (by decide +kernel) (bc (voP q75) (bc (vbP 0x2cb45191f960a64 q2) (bc (vbP 0x1c72cb4cd48e5924d395f920a64965 q2) (bc (vbP 0x58870ba4c5d4757a18a1aa1d95e q27) (bc (vbP 0x5cd8d1a125935d4897a58a597dd95e8e0a23a24a66 q14) (bc (voP q76) (bc (vbP 0x2082cb38e45191f9a0a64 q2) (bc (vbP 0x1c12c434524724844a48b48c9cd90e4d05d1a52a54918a5f9e0924a65 q42) (bc (voP q77) vc))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q86:V 53448478720 293605376 [200704,822083584,1090785280,17452564480,52613349376] 8:=vaP 0xffffffff 32 32 [(835129344,8)] (bc (voP q14) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q85:V 64440241980 8598326324 [60,3840,15728640,4296016132,17184064528,34368129056] 10:=vaP 0x7fffffffffffffff 8521760 9054305 [(30072112924,9),(64440241920,9),(47244643116,8),(60144222264,8)] (bc (vbP 0x3034044454895ca60b60d4915d289371575681785885985d89e81f8e28e3 q86) (bc (vbP 0x30940a44b48c44d59189259361571671785871985d8de89f8e18a2 q86) (bc (vbP 0x30340444648958a5cc49181285881985d8de q14) (bc (vbP 0x30440544640d59189259359685889985d8de8a2 q14) vc))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q84:V 64440487740 8598326324 [60,3840,245760,15728640,4296032516,17184130064,34368260128] 11:=vaP 0x7ffffffffffffffffffffff 32 32 [(64440241980,11)] (bc (voP q85) vc)
lemma sol3551 : root 3551 := va1 (Ms:=64440487740) (Ks:=11) (by decide +kernel) (voP q84)
def q87_t:vaa:=(.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (671088680,3,[40,536870944])) (.leaf (671088872,5,[192,232,536871072]))) (.branch 93 (.leaf (620757138,3,[146,16777218,553648258])) (.leaf (201326684,4,[12,80,67108884])))) (.branch 186 (.branch 155 (.leaf (150995019,4,[9,66,16777219])) (.leaf (620941458,3,[146,16781314,537055360]))) (.branch 217 (.leaf (92,3,[12,20])) (.branch 248 (.leaf (688033899,6,[41,66,16781315,537038880])) (.leaf (754974975,5,[210,16777263,553648303,620757175])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (537039083,5,[41,4099,537039008])) (.leaf (92,3,[20,80]))) (.branch 372 (.leaf (754974975,6,[45,210,16777263,553648291,620757175])) (.leaf (754974975,6,[45,210,16777219,553648303,620757175])))) (.branch 465 (.branch 434 (.leaf (738377980,6,[44,208,67125268,201326684])) (.leaf (754974975,6,[45,146,16777219,553648291,620757175]))) (.branch 496 (.leaf (671252712,6,[40,192,164032,537002144])) (.branch 527 (.leaf (151031874,5,[66,36930,16781314])) (.leaf (53343,6,[13,4099,16404,53248])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87_o:vz 755159295 218108005 q87_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87_b:V 755159295 218108005 [45,210,184320,16781315,67125268,537002144] 10:=vdP 0xffffffffffffffff 8521760 9320545 [(218157151,9),(688034027,9),(687866091,7),(738197756,7)] (vj (van q87_t) q87_o) (bc (vbP 0x6011426834444856c65075d05d26d36d56d875c q28) (bc (vbP 0x2c14824c45c61c748848c64d7907d27536146d86d975a8dc8de7df8e0 q10) (bc (vbP 0x2412c24c45465c72c82ca5cc6147566d87d985c8de8608e2 q11) (bc (vbP 0x2432c44c55465c74c84ca5cc6947566d87db85c8de8e2 q11) vc))))
lemma q87:V 49073541165 8808042533 [45,184320,1090523137,4362092548,34896740384,48318382080] 10:=vbP 0x8c8847805782 q87_b
lemma sol3567 : root 3567 := va1 (Ms:=49073541165) (Ks:=10) (by decide +kernel) (voP q87)
def q90_t:vaa:=(.branch 31 (.leaf (10485780,3,[20,8388624])) (.leaf (10485820,5,[40,60,8388656])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q90_o:vz 10915903 8392741 q90_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q90_b:V 10915903 8392741 [22,41,167936,266243,8519728] 8:=vdP 0x7ffffffff 0 0 [] (vj (van q90_t) q90_o) vc
lemma q90:V 44034330665 8598327329 [41,167936,1074008065,34368258080,44023414784] 8:=vbP 0x8c5843782 q90_b
lemma q91:V 715825194 176685088 [42,11010048,34086914,136347656,704643072] 7:=vaP 0x7ffffffff 0 0 [] vc
def q89_t:vaa:=(.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (10649792,4,[192,163840,8519808])) (.leaf (798720,3,[12288,266240]))) (.branch 93 (.leaf (77,3,[5,68])) (.leaf (2396237,5,[77,36932,266245])))) (.branch 186 (.branch 155 (.leaf (2928724,5,[84,45056,266244,532496])) (.leaf (2928724,4,[45056,266244,532564]))) (.branch 217 (.leaf (36932,3,[68,4100])) (.leaf (8785920,3,[135168,8519680]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (786455,5,[20,23,262149])) (.leaf (9318400,5,[143360,8519680,8785920]))) (.branch 341 (.leaf (232,3,[160,192])) (.leaf (8785920,3,[135168,266240])))) (.branch 434 (.branch 403 (.leaf (11182288,5,[172032,8519808,10649600])) (.leaf (11448320,5,[176128,798720,8785920]))) (.branch 465 (.leaf (569428,5,[84,4100,45140])) (.leaf (11182288,5,[172032,532688,2662480]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q89_o:vz 11448575 8917105 q89_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q89_b:V 11448575 8917105 [43,212,176128,266245,532498,8519840] 10:=vdP 0x7fffffffffffffff 8521760 9050209 [(10916077,9),(11272447,9),(11448532,9),(11448363,8)] (vj (van q89_t) q89_o) (bc (vbP 0x7838478c8 q90) (bc (vbP 0x2412822c35847c58468872ca88b7cc8d35d48d68d78608e3 q60) (bc (vbP 0x2c37854475cc5ce7d04925d37948d67987df q1) (bc (vbP 0x6413444c66cd552753 q91) vc))))
lemma q89:V 46182346795 10746335265 [43,176128,1074008065,2148016130,34368258080,46170898432] 10:=vbP 0x8c88477c5783 q89_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q88:V 46182349547 10746337313 [43,2752,176128,1074008129,2148016258,34368260128,46170898432] 11:=vaP 0xffffffffffffffffffffffff 32 32 [(46182346795,11)] (bc (voP q89) vc)
lemma sol3575 : root 3575 := va1 (Ms:=46182349547) (Ks:=11) (by decide +kernel) (voP q88)
lemma sol3579 : root 3579 := va1 (Ms:=61218463296) (Ks:=10) (by decide +kernel) (vbP 0x78778848a30b78c84d48e5505514928938545968588df8e0 q68)
def q93_t:vaa:=(.branch 217 (.branch 93 (.branch 31 (.leaf (2570,3,[10,2056])) (.branch 62 (.leaf (70720,3,[4160,69632])) (.leaf (1542,3,[6,1028])))) (.branch 155 (.branch 124 (.leaf (10485770,3,[10,8388616])) (.leaf (3598,5,[14,2056,2570]))) (.branch 186 (.leaf (3598,5,[14,1028,1542])) (.leaf (6292998,5,[4195332,6291456,6292992]))))) (.branch 310 (.branch 248 (.leaf (10750539,5,[8390664,10747969,10747979])) (.branch 279 (.leaf (103431,5,[7,4097,102400,103428])) (.leaf (1542,3,[1028,1536])))) (.branch 372 (.branch 341 (.leaf (70725,5,[5,4161,69637])) (.leaf (232974,5,[14,230404,231432]))) (.branch 403 (.leaf (15179328,5,[233472,4260864,8521728,14946368])) (.leaf (36867,3,[4097,36864]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q93_o:vz 15179343 8395778 q93_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q93_b:V 15179343 8395778 [15,233472,266305,4260868,8521736,14942208] 10:=vdP 0x7fffffffffffff 133152 145569 [(6657607,9),(170571,8),(14683662,7)] (vj (van q93_t) q93_o) (bc (vbP 0x1c12022c34072c858934a38b38c38e48f4507917927d38168d78e0 q41) (bc (vbP 0x1c13427844477887ca78e8d08df8e0 q2) (bc (vbP 0x1021435c52c684a88b8cc8d68988a28e3 q18) vc)))
lemma q93:V 61218463296 8598330368 [233472,14942208,1074008128,17184130048,34368260096,61203283968] 10:=vbP 0x8c4883842781 q93_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q92:V 65514495808 8598330368 [249856,15990784,1074008128,4296032512,17184130048,34368260096,65498251264] 11:=vaP 0x7ffffffffffffffffff 32 32 [(61218463296,11)] (bc (voP q93) vc)
lemma sol3581 : root 3581 := va1 (Ms:=65514495808) (Ks:=11) (by decide +kernel) (voP q92)
def q95_t:vaa:=(.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (92,3,[68,80])) (.leaf (36879,5,[4099,36864,36870]))) (.branch 93 (.leaf (10485932,5,[8388768,10485760,10485892])) (.leaf (10485892,3,[8388736,10485760])))) (.branch 186 (.branch 155 (.leaf (15,3,[3,6])) (.leaf (95,5,[70,80,92]))) (.branch 217 (.leaf (252,5,[80,92,196])) (.branch 248 (.leaf (10485892,3,[132,8388736])) (.leaf (102495,5,[70,4099,65616,102471])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (12779568,3,[196608,8519712,12582912])) (.leaf (95,5,[3,15,70]))) (.branch 372 (.leaf (172,3,[132,160])) (.leaf (4526097,3,[69632,266241,4456448])))) (.branch 465 (.branch 434 (.leaf (102495,5,[70,4099,69715,102470])) (.leaf (98396,5,[65616,98304,98328]))) (.branch 496 (.leaf (36870,3,[4098,36864])) (.branch 527 (.leaf (6389852,5,[98328,98372,4259920])) (.leaf (252,5,[160,172,196])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q95_o:vz 15175935 8392757 q95_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q95_b:V 15175935 8392757 [198,233472,266243,4259920,8519840,14942208] 10:=vdP 0xfffffffffffffff 545392672 596523233 [(10916015,9),(102495,7),(168111,7),(10748079,7),(14680316,7)] (vj (van q95_t) q95_o) (bc (vbP 0x6016c27437848468c84506d38d675885c79e85f q17) (bc (vbP 0x1415425835443055c784d8908d15d68d78588e2 q18) (bc (vbP 0x1015425835443053065c884d8908d25d68d78588e2 q18) (bc (vbP 0x1015828431c45c58888d35968d78e3 q18) (bc (vbP 0x8431c45c58878c8896 q18) vc)))))
lemma q95:V 61218459705 8598327345 [233472,14942208,1074008065,17184129040,34368258080,61203283968] 10:=vbP 0x8c8887843782 q95_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q94:V 61218463353 8598330417 [3648,233472,14942208,1074008129,17184130064,34368260128,61203283968] 11:=vaP 0xffffffffffffffffffffffff 32 32 [(61218459705,11)] (bc (voP q95) vc)
lemma sol3582 : root 3582 := va1 (Ms:=61218463353) (Ks:=11) (by decide +kernel) (voP q94)
lemma q97_b:V 1631 1045 [25,65,1042,1600] 6:=vaP 0xffff 0 0 [] vc
lemma q97:V 2748779071065 2199023256593 [25,65,1600,549755814928] 6:=vbP 0xa439c2 q97_b
lemma q98_b:V 104003 5122 [1600,4160,66561,102400] 5:=vaP 0x7fff 0 0 [] vc
lemma q98:V 2748779173440 2199023260672 [1600,4160,102400,549755880448] 5:=vbP 0xa429c1 q98_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q96_b:V 104031 5141 [25,1600,4161,66578,102400] 8:=vaP 0x3fffffff 133152 145569 [(1631,7),(104006,6),(98334,5)] (bc (vbP 0x9c2a43 q97) (bc (vbP 0x9c2a43 q98) (bc (vbP 0x30244348458558d5d05925d7 q13) vc)))
lemma q96:V 2748779173465 2199023260689 [25,1600,4161,102400,549755880464] 8:=vbP 0xa439c2 q96_b
lemma q100_b:V 44711283327 8740931617 [41,2624,687865856,1090519107,34896611364,44023414784] 8:=vaP 0x3fffffffffffff 0 0 [] vc
lemma q100:V 3411965643369 8740931617 [41,2624,687865856,44023414784,69809995841,1134408239136] 8:=vbP 0xa45a03902 q100_b
lemma q101_b:V 62159588943 9009368064 [3648,956301312,1090519105,17448305666,34896611332,61203283968] 8:=vaP 0xfffffffffffffff 0 0 [] vc
lemma q101:V 3979169762880 9009368064 [3648,956301312,61203283968,69809995840,567204119552,1134408239104] 8:=vbP 0xa44a039c2901 q101_b
lemma q102_b:V 26843648063 8589938705 [27,102404,1073745921,8589967368,17179934736] 6:=vaP 0xffffffff 0 0 [] vc
lemma q102:V 2569464287257 8589938705 [1073745921,8589967368,17179934736,68719476761,274878009344] 6:=vbP 0xa46983902 q102_b
def q99_t:vaa:=(.branch 31 (.leaf (671088680,3,[536870944,671088640])) (.leaf (156,3,[132,144])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99_o:vz 956366847 419433525 q99_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99_b:V 956366847 419433525 [57,390,3648,16781379,268444816,536889632,956301312] 10:=vdP 0x7ffffffffffffffffffffffff 545392672 596519009 [(687922031,9),(956366790,9),(939581884,8),(46815,7),(56175,7)] (vj (van q99_t) q99_o) (bc (vbP 0x7828438c990da0fa50 q100) (bc (vbP 0x7828438888c990d9cea0fa50 q101) (bc (vbP 0x1c21c32044451c64c85495cf5d05d27147566d86da71c q91) (bc (vbP 0x1014027831c428584788890a98b98da4e41085189f8a2923a65 q102) (bc (vbP 0x1411024032042c578684788990a98c78da4f99085189f923a65a67 q102) vc)))))
lemma q99:V 3979169762937 9009368113 [57,3648,956301312,61203283968,69809995841,567204119568,1134408239136] 10:=vbP 0xa50a0f9ce90d8c9888843782 q99_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=vao 3583 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2748779173465,2199023260689,8),(2775622616665,2757369005073,8),(2844342093376,77309412352,7),(2556579336192,283467845632,7),(3411277777472,77309413376,7),(2844342194176,558345752576,7),(3411965640704,1176972034048,7),(3411277942825,1108101566497,8),(3979169762937,9009368113,10)]) (by decide +kernel) (bc (voP q96) (bc (vbP 0x418827848454c754a58b5945967df8608a29e6 q76) (bc (vbP 0x88778878a2cb84c84d88e7929df920a649e5 q2) (bc (vbP 0x78780884c38e78f81081291f9a0861922a64 q2) (bc (vbP 0x8c778878a84c84d8ce792a1f920a64a65 q2) (bc (vbP 0x78788884c40e79089179291f9e0a64 q2) (bc (vbP 0x7428c4a066147969187598dca1ea1f8e0a64a25 q5) (bc (vbP 0x913a56a18a69 q90) (bc (voP q99) vc))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q104:V 41449687462 2257061924 [38,2432,9961472,637534208,2181562498,34904999968] 9:=vaP 0xffffffffffffff 32 32 [(41439725990,9)] (bc (vbP 0x2422834c62485497cb64c7d481769881a85e8a18a28e3 q60) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q105:V 47994374956 8799651876 [44,2816,11534336,738197504,8726249992,34904999968] 9:=vaP 0xffffffffffffff 32 32 [(47994372140,9)] (bc (vbP 0x1c324428624854a84b6cc5546d56d68176986db81c7de8608a18a28e3 q60) vc)
lemma q107:V 664694784 126357504 [10223616,17043456,34086912,68173824,654311424] 7:=vaP 0xfffffffff 0 0 [] vc
lemma q108:V 49392126894 10737420324 [46,2944,2147483778,8589935112,34359740448] 7:=vaP 0x7ffffffff 0 0 [] vc
lemma q109:V 61083746360 9000976432 [56,14680064,939524096,8726249480,17452498960] 7:=vaP 0xfffffffff 0 0 [] vc
lemma q110:V 47256177452 8598325284 [44,2816,11534336,8592032264,34368129056] 7:=vaP 0x7ffffffff 0 0 [] vc
lemma q111:V 53448478720 293605376 [200704,12845056,1090785280,17452564480,52613349376] 7:=vaP 0xffffffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q106:V 49404185518 10746333220 [46,2944,12058624,2148008066,8592032264,34368129056] 9:=vaP 0x7fffffffffffffff 34905131040 35995916385 [(40812153254,8),(49392126894,8),(49404182574,8),(49404185472,8),(47256177452,8),(15036056462,8)] (bc (vbP 0x30234338644848960c34d50e48f8125138157d88197da81b8de q107) (bc (voP q108) (bc (vbP 0x1025831044c57c66d47156d66d78587dc85d8de8e08a18e28e3 q109) (bc (vbP 0x54224484654824984a34c50e8508128557d87da85c8de820 q91) (bc (voP q110) (bc (vbP 0x3024034444885895ca4cd5515124d36147157567177587d985d81e7df8a18e2 q111) vc))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q112:V 50163878830 10972301348 [46,2944,771751936,2181038210,8724152840,34896611360] 9:=vaP 0xffffffffffffffff 32 32 [(41439725990,9)] (bc (vbP 0x2422834c62485497cb64c7d481769881a85e8a18a28e3 q60) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q113:V 50175934510 10981212196 [46,12058624,771751936,2181562370,8726249480,34904997920] 9:=vaP 0x7fffffffffffffff 32 32 [(47994372140,9)] (bc (vbP 0x1c324428624854a84b6cc5546d56d68176986db81c7de8608a18a28e3 q60) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q114:V 50175937408 10981214208 [2944,12058624,771751936,2181562496,8726249984,34904999936] 9:=vaP 0xffffffffffffffff 8521760 9320673 [(49404185472,8),(47994372096,6),(47982840576,6),(41439725952,6)] (bc (vbP 0x54224484654824984a34c50e8508128557d87da85c8de820 q91) (bc (vbP 0x74768b6cc5cd5115528d37556968178586db85c8618e2 q61) (bc (vbP 0x74774928a68b6cc6cd7516928d38178586db75c8e18e2 q61) (bc (vbP 0x74774828968b64c64d6917528d38177d88e0 q61) vc))))
def q103_t:vaa:=(.branch 62 (.branch 31 (.leaf (3648,3,[2560,3072])) (.leaf (95,5,[3,14,23]))) (.branch 93 (.leaf (8913955,4,[34,8389664,8912896])) (.branch 124 (.leaf (860,4,[12,584,768])) (.leaf (95,5,[14,72,92])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q103_o:vz 783814655 243796069 q103_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q103_b:V 783814655 243796069 [46,2944,12058624,34078851,136315464,545262624,771751936] 11:=vdP 0xfffffffffffffffffffffffff 142971416741920 156372805490785 [(647499191,10),(749735804,10),(12062719,10),(771756031,10),(783811711,10),(783814609,10),(3671007,8),(9964983,8)] (vj (van q103_t) q103_o) (bc (vbP 0x7c18058cb q104) (bc (vbP 0x8058478cb q105) (bc (vbP 0x7c18058478cb q106) (bc (vbP 0x7c18058478cb q112) (bc (vbP 0x7c18058478cb q113) (bc (vbP 0x7c18058478cb q114) (bc (vbP 0x3014024434845855c760870974a4cd5515125537948958d68d789879989d8de8e3 q111) (bc (vbP 0x30134238344548660864968b74c38d50e64f51361565875b q107) vc))))))))
lemma q103:V 50175937454 10981214244 [46,2944,12058624,771751936,2181562498,8726249992,34904999968] 11:=vbP 0x8cb8478057c1 q103_b
lemma sol3807 : root 3807 := va1 (Ms:=50175937454) (Ks:=11) (by decide +kernel) (voP q103)
lemma sol3823 : root 3823 := va1 (Ms:=50175934510) (Ks:=10) (by decide +kernel) (vbP 0x10359571b8a1 q46)
lemma q117:V 66588249984 10746334208 [3968,2148008064,8592032256,17184064512,34368129024,66571993088] 8:=vaP 0x3fffffffffffff 0 0 [] vc
lemma q118:V 630607909 92278821 [37,9699328,17043457,68173828,620756992] 7:=vaP 0x7ffffffff 0 0 [] vc
def q116_t:vaa:=(.branch 1550 (.branch 775 (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (4719744,3,[1152,524416])) (.branch 62 (.leaf (14180470,6,[54,524290,4218960,8405024])) (.leaf (11557740,5,[20544,2104072,2104108,8407072])))) (.branch 124 (.leaf (11557740,4,[20544,2104108,2120520,8407072])) (.branch 155 (.leaf (10508800,3,[20480,2101760])) (.leaf (6829697,4,[1664,536705,2626177]))))) (.branch 279 (.branch 217 (.leaf (7877471,5,[30,524291,536643,2101768])) (.branch 248 (.leaf (1572870,3,[6,524290])) (.leaf (11557740,6,[44,20544,2104072,8407072])))) (.branch 310 (.leaf (7866240,5,[1920,2622080,6292992])) (.branch 341 (.leaf (12082113,6,[20545,524417,2104192,8407040])) (.leaf (12082113,6,[524417,544961,2104192,8407040])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (9961510,5,[38,524290,1572870])) (.branch 434 (.leaf (14183873,6,[524417,4219969,8407040,8408448])) (.leaf (12082113,6,[2944,20545,524417,2626177,8407040])))) (.branch 496 (.leaf (5768598,5,[22,1430,524418,4195344])) (.branch 527 (.leaf (1572870,3,[6,1048580])) (.leaf (7866270,6,[30,524418,2099080,4719762]))))) (.branch 651 (.branch 589 (.leaf (14183873,6,[3456,524417,4219969,8931457])) (.branch 620 (.leaf (14159286,5,[3456,524418,1573248,8390710])) (.leaf (1573319,6,[71,449,524419])))) (.branch 713 (.branch 682 (.leaf (12079169,5,[20545,2625537,10506240])) (.leaf (15761276,6,[28736,2101768,4203536,8407100,8408892]))) (.branch 744 (.leaf (14183873,6,[24641,524417,4203520,8407040,8408448])) (.leaf (12082113,6,[20545,524417,2104192,8931457]))))))) (.branch 1147 (.branch 961 (.branch 868 (.branch 806 (.leaf (7866270,6,[30,2099080,2623370,4195358])) (.branch 837 (.leaf (7866270,6,[524418,2099080,2099102,4719762])) (.leaf (11554924,6,[44,20588,2101256,8405024])))) (.branch 899 (.leaf (7866270,6,[30,524418,2099080,4195358])) (.branch 930 (.leaf (7866270,6,[30,1920,2622090,4719762])) (.leaf (8413303,5,[3,54,24695]))))) (.branch 1054 (.branch 992 (.leaf (3674191,6,[524291,528451,2101256,2101262])) (.branch 1023 (.leaf (14180471,6,[54,524291,4218961,12607601])) (.leaf (13131827,5,[50,524291,4743187])))) (.branch 1085 (.leaf (4728001,3,[1152,4203584])) (.branch 1116 (.leaf (4727937,5,[8193,9345,524417])) (.leaf (4726803,5,[8193,8211,524291])))))) (.branch 1333 (.branch 1240 (.branch 1178 (.leaf (13131891,5,[50,524291,4218961])) (.branch 1209 (.leaf (4744403,5,[16402,17536,524419])) (.leaf (14183873,6,[3456,24641,524417,4203520,8407040])))) (.branch 1271 (.leaf (1573254,5,[384,524418,1573248])) (.branch 1302 (.leaf (4202579,3,[3,18])) (.leaf (7878593,6,[12353,14273,524417,2626177,4203520]))))) (.branch 1426 (.branch 1364 (.leaf (14159286,5,[524418,4195344,5767168,8390710])) (.branch 1395 (.leaf (15757436,6,[60,2101256,4223056,8405024])) (.leaf (3675087,6,[14,524419,528579,2102152])))) (.branch 1488 (.branch 1457 (.leaf (6829697,5,[1664,12289,524417,2626177])) (.leaf (8931457,4,[2176,16385,524417]))) (.branch 1519 (.leaf (1572870,3,[524290,1572864])) (.leaf (15761276,6,[3900,28736,2101768,4203580,8407072])))))))) (.branch 2325 (.branch 1922 (.branch 1736 (.branch 1643 (.branch 1581 (.leaf (12079169,5,[20545,2101248,2625537,8404992])) (.branch 1612 (.leaf (4719762,5,[18,524418,4718610])) (.leaf (14180471,6,[54,524291,4218961,8937571])))) (.branch 1674 (.leaf (3675087,6,[910,4175,524419,2101768])) (.branch 1705 (.leaf (10510140,5,[21520,8407072,10510120])) (.leaf (10506280,5,[40,20520,8405024]))))) (.branch 1829 (.branch 1767 (.leaf (4719774,5,[30,1160,524418])) (.branch 1798 (.leaf (5768598,5,[22,1408,524418,4195350])) (.leaf (14183873,6,[3456,524417,549057,4203520,8407040])))) (.branch 1860 (.leaf (3674191,6,[4161,4175,524291,2625547])) (.branch 1891 (.leaf (3670030,5,[14,2097160,3145740])) (.leaf (1573319,6,[65,71,455,524419])))))) (.branch 2108 (.branch 2015 (.branch 1953 (.leaf (14183873,6,[3456,24641,4727937,8931457])) (.branch 1984 (.leaf (14180471,6,[54,524291,4218961,12607607])) (.leaf (3675087,6,[6,4161,524419,1572935])))) (.branch 2046 (.leaf (12082159,6,[20545,2104238,2628491,2628527,8407072])) (.branch 2077 (.leaf (3674191,6,[14,4161,524291,2101256])) (.leaf (9977959,6,[38,16487,524291,8405024]))))) (.branch 2201 (.branch 2139 (.leaf (10506240,3,[20480,8404992])) (.branch 2170 (.leaf (16487,3,[3,38])) (.leaf (6828059,6,[26,12289,524291,4726803])))) (.branch 2263 (.branch 2232 (.leaf (11554924,5,[44,20544,2101256,8405024])) (.leaf (4172,3,[4104,4160]))) (.branch 2294 (.leaf (6829697,6,[1664,12289,524417,2101760])) (.leaf (5767190,5,[22,4194320,4718610]))))))) (.branch 2697 (.branch 2511 (.branch 2418 (.branch 2356 (.leaf (1572935,5,[3,65,71,524291])) (.branch 2387 (.leaf (14183873,6,[3456,524417,4219969,4744385,8407040])) (.leaf (11554924,6,[44,20544,8405024,10506280])))) (.branch 2449 (.leaf (14183873,6,[3456,4219969,8407040,8931457])) (.branch 2480 (.leaf (9977959,6,[38,16449,8405024,8929315])) (.leaf (12079215,6,[20545,524335,2625547,8405038]))))) (.branch 2604 (.branch 2542 (.leaf (9980391,6,[2470,16449,524419,540903,8407072])) (.branch 2573 (.leaf (9977959,6,[38,16449,8405024,9453668])) (.leaf (14183873,6,[3456,524417,4219969,8415297])))) (.branch 2635 (.leaf (9977959,6,[38,16449,524291,8929315])) (.branch 2666 (.leaf (11557740,6,[20544,2101768,8407072,8407840,8407852])) (.leaf (5768598,6,[22,1408,524418,1573254])))))) (.branch 2883 (.branch 2790 (.branch 2728 (.leaf (16487,5,[38,16416,16419])) (.branch 2759 (.leaf (14159286,6,[3456,524418,4195382,8390710])) (.leaf (5768598,6,[22,1408,524418,1048836])))) (.branch 2821 (.leaf (11554924,6,[44,20544,2101256,3149900])) (.branch 2852 (.leaf (5768598,6,[22,1408,524418,4195344,5768576])) (.leaf (5768598,6,[22,524418,4195344,5767190]))))) (.branch 2976 (.branch 2914 (.leaf (8929315,4,[34,16385,8405024])) (.branch 2945 (.leaf (5776855,6,[8257,9687,524419,4203542])) (.leaf (15761216,6,[3840,28736,2101760,6305280,8407040])))) (.branch 3038 (.branch 3007 (.leaf (3674191,5,[14,524303,528451,2101256])) (.leaf (528591,5,[14,4161,4232,524419]))) (.branch 3069 (.leaf (11554924,5,[44,4104,20544,8405024])) (.leaf (11554924,6,[44,2101256,8405024,11534336])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_o:vz 16285695 8920117 q116_t=true:=by decide +kernel
def q116_k:Nat→List W→Nat:=va0 0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x160a0d802c141b000408678038104f01e0fe800160975c04420118058059600b00b2c02c141b002c02cb00d80db6000080ce016016580582db60098406701b0db820261019c04c24f380b8506f013080ce0361b704058283600d86dc10030008e016000580341b408000104c0160a0d801a0c06c000203380a05000013080ce00e0413c05c2df7803813cf01b0c0ee0361b70400c00e38038000e0070209e0361b70402c02cb0048049e0140a05002817cf001c09e780d860770090092402e141040783fbe001800060110910201a0da0401c09e780f0707c01b01b6c01e0df0402010298018018601b0db820121934c0643039804820130090490201209304064301980d860770070209e020181dc03c03cf0078079e0160a0d801e01e7803c03cf00b85bc101b0db8203c1fdf005c2820801801c701b01b6c0361b70403c03cf0018000600b00b2c02e16f0406c36e0809800260170b78202e16f0403c03c000b05b6c0030000c01e0cd7c0341b4080a05a000160b6d802c16db006c303b00480480 0x58000000b000000070000000e00001e00000081040000011000000160000002c000000b0000000b00000d800000004c0000005800028200000002600001b000000009800004d3000050410000004c00003600000001600000d80000000060000005800003400000100800000058000000680000001800050000000004c000000380002820800000060000006c0000360000000208000000e0000208200003600000000b0000001e000000500001504000001c7000000360000002400014104000079e000800020000110000001a0000000070000003c001001040000c10400000018000018000001b00000100480000019000020010000400200001200000001900000036001000060000000c000000f0000001e0000005800200208000000f000050410000c0820001c10000028208000004700001b0000003600000000f000000060000002c00002e00004004080000026001001020001410400003c00000002c0000000c000000780000340000050000000a08000014100000001b00000480 0x4020100000402000008208008000f0000e0800000975c00020008008008200000b000001410000002c0000800820000804000001600010090400004041001001020001010400020208008002f000080820101910400028200008008100000082010000400001800800010400000a0800000c004000001300804000000080ce000041040100dd70000104100100006000181040000023802000080000209e0020020400002c0000004880000a050020120800000827800800030010010400804000000382000180000000080020000c004004004180201008008008200000df040000009000800820000c08200011200004000180002013000049020100910000400018008000300102086000000d800003c0000800820000a0d800801e2001003c40008008100100102008048200140800800001c1001001040020020400400410010000400000b2c000141040203220800800020010a18200200204014014000005040001000040020000c0041840802012000040365800806c20004000100080080 0x100804000014100000084400081043004024000020020c040201000400410001001040080402000400410040043600008046002002080402410000800030080c8820201008000400418028100b01008040020120000402010004064410000008e01200048004004080000000004020100020000c000000000000000001000060020000c0140dc5800800830080c0a20120920400000e38030000c00100006002183040040041000800820100804002817ca00040041804060510090002400a04004010090400000000001001020020020400408618040705000b0000000200204000000000180180001001020020020c020302880080003001001020000000002430098040605100402010000181dc0140145002007880040201000801e7801403c500201b800080480001009040050280000080083003003000101910401003c40000000000100104002002040402400001800060040370000806e00030030000201b08000000000020c10c0140940800000000040b69000806cb0020302800000000 0x16000000201008000400418020100800c06c00010090580000000005800160080082000c0413000800820080083600000000006006180402590008840230100d0820241019000420738080402e01108046022122040502814004864c10010000600000000010090000000000010080400120804c00000000000000001008040008040200140dd7801800470180c0ee022122040040041800000000050201601009000020020b0000000000000000000000000100904008860630000000002010000020121e000000000000000000a04a0401009c4008040200100106c00a04a0400000000000000000804800000000000000000000000000000000000000000000000000c060710040201c0000000002402490040041e0100804001201248020020f0088488101009000020120f00000000000000000100106c022122040240249000000000080082000a04a0404026c000000000010090000201200000000000080482000000000008048200000000000000000100904002012080040201000000000 0x10090000000000000000000000000000b00b0000000000000000000000000000000000000000004025960000000000000000000000000402410000000000000000000000000000000000804800000000000000000000000000000000000000000000000000000000000000000000000000000000040241000000000000000000000000000000000000000000000000020120000000000000000000000000000000000000000000000000000000000000000004024100000000000000000000000000000000000000000000000001009000000000000000000010090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001009b0002013cf000000000000000000000000000000000000000000000000000000002012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xc000000140000002800000050000000c000000180000002000000060000000c000000180000003000000060000000a000000180000003000000060000000c000000180000003000000060000000c000000180000003000000060000000a000000140000003000000030000000a000000180000001800000030000000c000000180000003000000060000000c000000180000003000000050000000c000000180000002800000050000000a000000140000003000000060000000a0000001400000030000000300000008000000140000003000000060000000a000000180000001800000050000000c000000140000002800000050000000a0000000c0000002800000060000000c000000140000003000000060000000c000000180000003000000060000000c000000180000002800000060000000a000000180000003000000030000000a000000180000003000000050000000c0000001800000028000000600000006000000140000002000000030000000800000014000000300000003
abbrev q116_p:List (Nat×Nat):=[(16285633,9),(12079215,9),(7866270,8),(14159286,8),(3675087,8)]
abbrev q116_r:=vff 16285695 8920117 11 [62,3968,28737,524419,2101768,4203536,8407072] q116_p
abbrev q116_q:=vf3 16285695 0x7ffffffffffffffffffffffff 545392672 11 q116_r
abbrev q116_s:=vde (veo q116_t q116_k) 16285695 8920117 0x7ffffffffffffffffffffffff 545392672 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_c0:((q116_q.drop 0).take 6).all q116_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_c1:((q116_q.drop 6).take 6).all q116_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_c2:((q116_q.drop 12).take 6).all q116_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_c3:((q116_q.drop 18).take 6).all q116_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_c4:((q116_q.drop 24).take 6).all q116_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_c5:(q116_q.drop 30).all q116_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_slv:q116_r.all (vde (veo q116_t q116_k) 16285695 8920117 0x7ffffffffffffffffffffffff 545392672 11)=true:=vir (veo q116_t q116_k) 16285695 8920117 7365578 0x7ffffffffffffffffffffffff 545392672 8 q116_r (by decide +kernel) (vco (xs:=q116_q) (p:=q116_s) (d:=0) q116_c0 (vco (xs:=q116_q) (p:=q116_s) (d:=6) q116_c1 (vco (xs:=q116_q) (p:=q116_s) (d:=12) q116_c2 (vco (xs:=q116_q) (p:=q116_s) (d:=18) q116_c3 (vco (xs:=q116_q) (p:=q116_s) (d:=24) q116_c4 q116_c5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_b:V 16285695 8920117 [62,3968,28737,524419,2101768,4203536,8407072] 11:=vdP 0x7ffffffffffffffffffffffff 545392672 596523170 q116_p (vj q116_k q116_o) (bc (vbP 0x7c180784d88e8cf q117) (bc (vbP 0x1c12422832c45867c72482ca58c84d88f8d58d78e08e3 q60) (bc (vbP 0x3023433844454885c978a7cb4cd58e54f5124d35145558168d78d881f q37) (bc (vbP 0x1411422c33055c638844948b60c60d44f5125d3694757698 q118) (bc (vbP 0x3413824434845c77887c980a44d5ce7cf5127d35d47958d67df q37) vc))))) q116_slv
lemma q116:V 66588250046 10746334260 [62,3968,2148008066,8592032264,17184064528,34368129056,66571993088] 11:=vbP 0x8cf88e84d8077c1 q116_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q115:V 66588503998 10746334260 [62,3968,253952,2148016258,8592065032,17184130064,34368260128,66571993088] 12:=vaP 0xffffffffffffffffffffffffffffffffffff 32 32 [(66588250046,12)] (bc (voP q116) vc)
lemma sol3831 : root 3831 := va1 (Ms:=66588503998) (Ks:=12) (by decide +kernel) (voP q115)
lemma q122:V 10119590 8914980 [38,2432,532610,8521760,9961472] 6:=vaP 0x7ffffffff 0 0 [] vc
lemma q123:V 886263040 343936000 [3328,13631488,272696320,545392640,872415232] 6:=vaP 0x7ffffffff 0 0 [] vc
lemma q124:V 41439879206 2248146980 [38,637534208,2181046274,34896740384,40802189312] 6:=vaP 0x7ffffffff 0 0 [] vc
def q121_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (637689894,4,[33562662,67125252,537002016,570564642,637534208])) (.leaf (1572870,3,[6,524290]))) (.branch 93 (.leaf (15,3,[3,6])) (.branch 124 (.leaf (1597455,5,[15,532483,1572870])) (.leaf (613416960,3,[545259520,603979776]))))) (.branch 217 (.branch 186 (.leaf (10100761,3,[532481,8519705,9961472])) (.leaf (1572870,3,[524290,1572864]))) (.branch 248 (.leaf (637689894,5,[33562662,537002016,570564642,637534208])) (.branch 279 (.leaf (10100753,3,[17,532481,8519696,9961472])) (.leaf (637689894,4,[38,33562626,67125252,537002016,637534208]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q121_o:vz 647651391 109576229 q121_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q121_b:V 647651391 109576229 [25,38,9961472,34086915,545390640,637534208] 9:=vdP 0xffffffffffffff 8521760 9054369 [(647651366,8),(647651353,7),(10117183,7),(637689919,7)] (vj (van q121_t) q121_o) (bc (vbP 0x14344f654755698 q20) (bc (vbP 0x4174268368414564664868974c44e5d4 q122) (bc (vbP 0x2012822c34045856865095cb4cc70e45171275471571875b75d q123) (bc (vbP 0x7c18048c5 q124) vc))))
lemma q121:V 41449840678 2257059876 [38,9961472,637534208,2181570562,34905128992,40802189312] 9:=vbP 0x8c58047c1 q121_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q125:V 664694823 126357541 [39,10223616,17043457,34086914,545390624,654311424] 9:=vaP 0x7fffffffffffffff 133152 145633 [(647651366,8),(1863687,6),(630607872,6)] (bc (vbP 0x14344f654755698 q20) (bc (vbP 0x1812822c32872cb4cd40e44f5114925135945d55d7 q61) (bc (vbP 0x48730b60c5cd48f4517525135d55d769875b q61) vc)))
lemma q126:V 10385895 8919077 [39,2496,266305,532610,8521760,10223616] 8:=vaP 0x7fffffffffffffff 0 0 [] vc
lemma q127:V 766955565 226496549 [45,11796480,17043457,136347656,545390624,754974720] 8:=vaP 0xffffffffffffffff 0 0 [] vc
lemma q128:V 664697280 126359552 [2496,10223616,17043520,34087040,545392640,654311424] 8:=vaP 0x7fffffffffffffff 0 0 [] vc
def q120_t:vaa:=(.branch 2294 (.branch 1147 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (1572870,3,[524290,1572864])) (.leaf (630607909,6,[9699328,17043493,545390624,620756992]))) (.branch 93 (.leaf (1863687,6,[7,266241,524290,1835015])) (.leaf (637692326,6,[33562790,33565058,537004064,637534208])))) (.branch 186 (.branch 155 (.leaf (10103168,3,[534912,8521728,9961472])) (.leaf (604129572,4,[2340,537004064,537004320,603979776]))) (.branch 217 (.leaf (637689894,4,[38,33562626,537002016,637534208])) (.branch 248 (.leaf (1572870,3,[6,1048580])) (.leaf (647653760,6,[545392640,638069120,647495680])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (1572870,3,[6,524290])) (.leaf (630607872,4,[9699328,545390592,621023232]))) (.branch 372 (.leaf (637689894,4,[33562626,33562662,537002016,637534208])) (.leaf (162240,5,[2496,12480,141440])))) (.branch 465 (.branch 434 (.leaf (613566756,6,[9437220,9439488,545392672,603979776])) (.leaf (119304640,6,[1835008,1864128,17043520,34087360]))) (.branch 496 (.leaf (647653760,6,[158080,9963904,34087040,545392640])) (.branch 527 (.leaf (654473664,6,[2496,553785408,570566784,654311424])) (.leaf (654473664,6,[33565120,50344128,537004032,654311424]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (8785920,3,[8519680,8650752])) (.leaf (620910949,6,[2368,16781413,537004064,620756992]))) (.branch 651 (.leaf (1864128,4,[266304,532928,1835008])) (.leaf (1863687,4,[266247,532482,1835008])))) (.branch 744 (.branch 713 (.leaf (10385856,6,[266304,534976,1864128,10223616])) (.leaf (10385856,6,[266304,8521728,9850880,10223616]))) (.branch 775 (.leaf (10385856,6,[534976,8521728,10119552,10223616])) (.branch 806 (.leaf (613566720,5,[545392640,603982080,613416960])) (.leaf (1864128,5,[448,266304,532608,1835456])))))) (.branch 992 (.branch 899 (.branch 868 (.leaf (10119590,6,[532610,8521760,9961510,9963904])) (.leaf (1864135,6,[7,266695,532610,1835463]))) (.branch 930 (.leaf (630607872,5,[9699328,17043456,545390592,620756992])) (.branch 961 (.leaf (613416960,3,[545259520,603979776])) (.leaf (613416960,3,[9437184,545259520]))))) (.branch 1054 (.branch 1023 (.leaf (620910912,6,[2368,153920,16781376,537004032])) (.leaf (620763456,5,[536872960,620756992,620759360]))) (.branch 1085 (.leaf (153920,4,[2368,133120,137280])) (.branch 1116 (.leaf (630607872,6,[151552,17043456,545390592,620756992])) (.leaf (603982080,3,[2304,536872960])))))))) (.branch 1705 (.branch 1426 (.branch 1271 (.branch 1209 (.branch 1178 (.leaf (620910949,6,[2368,16781413,537004069,620756992])) (.leaf (613416960,3,[68157440,603979776]))) (.branch 1240 (.leaf (654473664,6,[33565120,537004032,553785408,654311424])) (.leaf (9853285,6,[2405,266305,8521760,9699365])))) (.branch 1333 (.branch 1302 (.leaf (620910912,5,[16781376,537004032,620756992,620908544])) (.leaf (10385856,6,[534976,8521728,10223616,10227776]))) (.branch 1364 (.leaf (620910912,4,[16783680,537004032,537004352,620756992])) (.branch 1395 (.leaf (620910912,5,[2368,16781376,537004032,620756992])) (.leaf (9853248,5,[266304,8521728,9699328,9850880])))))) (.branch 1550 (.branch 1488 (.branch 1457 (.leaf (10385856,6,[534976,801216,8521728,10223616])) (.leaf (604129572,5,[2304,2340,537004064,603979776]))) (.branch 1519 (.leaf (119304199,6,[7,1835008,34086914,117706753])) (.leaf (1863687,6,[7,532482,1597446,1835008])))) (.branch 1612 (.branch 1581 (.leaf (620910912,4,[2368,537004032,620761152])) (.leaf (620910912,6,[151552,16781376,537004032,620756992]))) (.branch 1643 (.leaf (1839111,3,[1314821,1835008])) (.branch 1674 (.leaf (10385856,6,[534976,798912,8521728,10223616])) (.leaf (647653760,5,[9961472,34089344,545392640,637534208]))))))) (.branch 1984 (.branch 1829 (.branch 1767 (.branch 1736 (.leaf (137317,3,[2112,4197])) (.leaf (1863687,5,[7,266241,532482,1835008]))) (.branch 1798 (.leaf (1863687,6,[7,266241,532482,1835015])) (.leaf (603982080,3,[536872960,603979776])))) (.branch 1891 (.branch 1860 (.leaf (637534246,4,[33554434,536870944,637534208])) (.leaf (620910912,4,[2368,149760,537004032]))) (.branch 1922 (.leaf (637692326,6,[33562754,33565058,537004064,637534208,637534246])) (.branch 1953 (.leaf (620910949,6,[2368,537004064,620757029,620761153])) (.leaf (1864135,4,[266305,532935,1835008,1843650])))))) (.branch 2139 (.branch 2046 (.branch 2015 (.leaf (654473664,6,[158080,33562752,33565120,537004032])) (.leaf (10385856,6,[266304,534976,8788032,10223616]))) (.branch 2077 (.leaf (786435,3,[524290,786432])) (.branch 2108 (.leaf (10119590,6,[532610,1597830,9961510,9963904])) (.leaf (630607872,5,[1331200,9699328,17043456,545390592]))))) (.branch 2201 (.branch 2170 (.leaf (604129572,5,[2304,537004064,603979776,604127232])) (.leaf (630607872,6,[17043456,545390592,620756992,630456320]))) (.branch 2232 (.leaf (570425378,3,[536870944,570425344])) (.branch 2263 (.leaf (620910949,6,[2368,537004064,604129536,620756992])) (.leaf (798723,5,[3,532482,786435]))))))))) (.branch 3441 (.branch 2852 (.branch 2573 (.branch 2418 (.branch 2356 (.branch 2325 (.leaf (630607872,6,[9699328,545390592,613564416,620756992])) (.leaf (637534246,5,[536870944,570425378,637534208]))) (.branch 2387 (.leaf (10356775,5,[262183,524290,8521760,10225664])) (.leaf (570564642,4,[33562626,570425344,570425378])))) (.branch 2480 (.branch 2449 (.leaf (1839168,3,[524352,1835008])) (.leaf (1864135,5,[7,532610,1835463,1839169]))) (.branch 2511 (.leaf (637692326,6,[537004064,637534208,637542566,637544834])) (.branch 2542 (.leaf (1597446,3,[1048580,1572864])) (.leaf (9853248,5,[2368,153920,266304,8521728])))))) (.branch 2697 (.branch 2635 (.branch 2604 (.leaf (630607872,4,[26480640,545390592,546701312,620756992])) (.leaf (637689894,5,[33562662,537002016,570564642,637534208]))) (.branch 2666 (.leaf (1864135,6,[455,266695,532610,1835015])) (.leaf (620910912,5,[2368,16783680,537004032,620756992])))) (.branch 2759 (.branch 2728 (.leaf (1839111,5,[7,524290,1835015])) (.leaf (647495718,5,[9961472,545259552,638058498,647495680]))) (.branch 2790 (.leaf (10385856,6,[534976,8521728,10227776,10231936])) (.branch 2821 (.leaf (637536678,5,[536872992,637534208,637536642])) (.leaf (9853285,6,[2405,8521760,9699365,9703489]))))))) (.branch 3131 (.branch 2976 (.branch 2914 (.branch 2883 (.leaf (10385856,6,[8521728,9850880,10223616,10227776])) (.leaf (637692326,6,[2432,537004064,637534208,637542530,637542566]))) (.branch 2945 (.leaf (119304199,6,[1835008,1863687,17043463,34086914])) (.leaf (137319,5,[2,2151,133159])))) (.branch 3038 (.branch 3007 (.leaf (10385856,6,[534976,8788032,9054336,10223616])) (.leaf (10119590,6,[8521760,9054370,9961510,9963904]))) (.branch 3069 (.leaf (119304199,6,[7,1597446,1835015,34086914])) (.branch 3100 (.leaf (798915,6,[3,195,532610,786432])) (.leaf (647651366,6,[9961510,546963488,579477538,637534208])))))) (.branch 3286 (.branch 3193 (.branch 3162 (.leaf (10119590,6,[526722,8521760,9961472,9961510])) (.leaf (637692326,6,[33562790,33565058,570566818,637534208]))) (.branch 3224 (.leaf (1863687,6,[266241,532482,1835008,1863680])) (.branch 3255 (.leaf (654473664,6,[16781376,33565120,537004032,570566784,654311424])) (.leaf (9320640,5,[534720,8521728,9175040]))))) (.branch 3348 (.branch 3317 (.leaf (630607872,6,[9699328,17043456,562434048,620756992])) (.leaf (620910949,6,[2368,16781413,537004064,620757029]))) (.branch 3379 (.leaf (10119590,6,[534914,1597830,9961472,9961510])) (.branch 3410 (.leaf (553785408,5,[537004032,553648128,553650240])) (.leaf (620910949,6,[2368,16781377,537004069,620756992,620757029])))))))) (.branch 3999 (.branch 3720 (.branch 3565 (.branch 3503 (.branch 3472 (.leaf (10383399,6,[266279,532482,1863687,10223616])) (.leaf (620910912,6,[16781376,537004032,620756992,620759360]))) (.branch 3534 (.leaf (10385856,6,[2496,266304,532608,8521728,10223616])) (.leaf (620910949,6,[2368,16781377,537004064,620756992,620757029])))) (.branch 3627 (.branch 3596 (.leaf (654473664,6,[2496,33562752,570566784,654315584])) (.leaf (647495718,6,[9961472,34078722,545259552,647495680]))) (.branch 3658 (.leaf (10383360,6,[532480,798720,1863680,10223616])) (.branch 3689 (.leaf (1864135,6,[7,266305,532610,1835008,1835463])) (.leaf (10385856,6,[2496,266304,532608,1864128,10223616])))))) (.branch 3844 (.branch 3782 (.branch 3751 (.leaf (1863687,6,[7,266241,798723,1835008])) (.leaf (1863687,6,[7,266241,1331205,1835015]))) (.branch 3813 (.leaf (10385856,6,[266304,532608,534976,8521728,10223616])) (.leaf (620910912,6,[16781376,83906880,620756992,620759360])))) (.branch 3906 (.branch 3875 (.leaf (613564452,5,[9437220,545390624,613416960])) (.leaf (10385856,6,[2496,266304,8521728,9853248,10223616]))) (.branch 3937 (.leaf (1864135,6,[7,455,266305,532610,1835008])) (.branch 3968 (.leaf (153957,5,[2368,2405,133152,137313])) (.leaf (10385856,6,[534976,8521728,8788032,10223616]))))))) (.branch 4278 (.branch 4123 (.branch 4061 (.branch 4030 (.leaf (613416996,5,[545259552,603979776,613416960])) (.leaf (10119590,6,[38,2432,532610,8521760,9961472]))) (.branch 4092 (.leaf (647495718,6,[9961472,9961510,34078722,545259552])) (.leaf (9320640,6,[2240,532608,8521728,9175040])))) (.branch 4185 (.branch 4154 (.leaf (620910912,5,[2368,16781376,83906880,620756992])) (.leaf (102260742,5,[6,1572864,34086914,102236160]))) (.branch 4216 (.leaf (1863687,5,[7,532482,1835008,1839105])) (.branch 4247 (.leaf (1863687,5,[266241,532482,532487,1835008])) (.leaf (8788032,5,[2112,137280,8521728])))))) (.branch 4433 (.branch 4340 (.branch 4309 (.leaf (1863687,6,[7,28672,266241,532482])) (.leaf (798720,3,[532480,786432]))) (.branch 4371 (.leaf (630610240,6,[2368,153920,26480704,545392640,620756992])) (.branch 4402 (.leaf (647495718,6,[38,9961472,34078722,545259552])) (.leaf (1864135,6,[7,455,266695,532610,1835008]))))) (.branch 4495 (.branch 4464 (.leaf (10385856,6,[2496,266304,8521728,9054336,10223616])) (.leaf (637692326,6,[38,33565058,537004064,637534208,637542530]))) (.branch 4526 (.leaf (1863687,5,[7,266241,1331205,1835008])) (.branch 4557 (.leaf (637692326,6,[38,2432,33562754,537004064,637534208])) (.leaf (630460416,5,[545259520,620756992,630456320]))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_o:vz 664697319 126359589 q120_t=true:=by decide +kernel
def q120_k:Nat→List W→Nat:=va0 0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x4b2820009809a69800e3803a60269a6013cf3800071c71d34c001325965940001860000071c01c0430c20001c70070038e00e186180192812ca0008e38c04d30004c0269a6992480012009e79c00004b2ca0071c71c04f3ce0249240244a04b2800279e70000e3803801c7007013cf3800071c71c04f3800269800264e04f3809409659404f3ce025025940013ce04e940965950810c20009a69a64a04b2ca965940000471c60270279c00038e00e9809a69804d34d3269a6026001861861c71c01c04d34d3009e79c0000430ce1c71c01d30134d3009e79c0012cb2ca9800269804f3ce0269800260038200e9409650000e38e3a60260264b2ca0000259650000c3003260269a60038e38e007041011011011009e08274c00004c965940000061801a502596544000044965940012012492259650000134d34c0030000c04f3ce0270279c00038e38e9409659530134d3250259404c00004c9000240000e3803801c7007000430ca9a69a60004f3ce0001c10074a04b2809409650000e3803871c7007480492480279e70004b2ca0250259404a04b2800279e7012812ca0009659654e04f380924000012812cb2a40009004b2ca000000965012800ca02502594049200000924000012cb2800001c71c70134d34c0071c7012492480009e79c0013cf3800279e70000e3803801c71c04a04b2ca021840013813ce0270279c04d34d3001c71c7012492492000279c04c04c04c9659400000c0003269a69800030000c980980992012492009a29804c04d34c0071c01d2cb281280180006 0x4100000000000098000000380000026000013800000001c000001300000940001040000000001c0000420000410010000000e0000001800004a0000008c001300000000000990400010000829c0000012800000001c00004e0009000240200208000104100000000380000007000013800000001c004100000980000000013800000250000004e0010010400008204e000025010010400000829820000128002500000004146001001040000820020800829800404c100980026000000060000001c0410410000829c0000000040070000000004c000820800000012ca8000208000414e0009800000000000e0000250000000e38200202603282000000025000080002200208200000000e0020010010010010004002740000040025000000000001800009404000004004104000000048000145000001041040020000800208200002698000082082000025001001041000009400400000480002000000000380000007000010800260000000414e0001410050004a00000002500000000380000007000012000020a700002082000000940020032800020a700080082000000965040053801040000000004a0000009000004a00000002501000040000000940012000008200000004a00000000000700104104000007010410400000829c00008208000104100002080380041040000012800208000010014e0000009c00004d300007000000480012000009c004004004025000000000003208208000000000c000000980000492000829800400414c0000001c04a000000080002 0x4a00000000002600002080082002982000820800000071c04c000000025940001800000001c0000010c200008200200104004006000000800820000820800130004c00002601200000000820800000012ca0000071c0020820208200200a00a28000208200002080080041001000820800010410400618000208000204004100040041040020820200208000010400404004105080000000186186020020ca041040000410400020029c0001040040800a6080410410209a00200000018600618018045145100861840000010ce0071c01d0010410009650000104104098000000041040020800020001000040400650000208e3a0020020410400000009650000c0000260000000010410400700001100000000080002440000448208000000410012002082044000000820800010010410009400000030c30c0030000000414e0020020800010438e8008208010014c1000249004000004090000000002080080041001000020ca0820a6000061860001c000002002080800820000041001001c0000000012480030e700041040001001040400410000208200100104000004104140041000900000000800832a0000800020820000008200128000000002594041000000900000000820800000411c70104104000104101200048000820800010410000020a7000041001000821c0020020ca02100000180186021021840013013000071c7000480480000030c00400404c8208000000400012608298000200008080080090010410008208000400530400104004082081280180000 0x4b2800000800820800a2802a0020820010410000010471c1040001019410400000000000104004041040000082007003800000820800828028a000820800041000040020820924800000086184000041040001041040410400249000004a0000000020a70000a2802800c3003001041000020820800e38002080002044045100800820800041040250000000038e00e800820950800420009800004004104086184000046000020020800003800008808a28804c0000228a2022001041040070001c04c0013008a28800004104e0410401d3000000009c00000128004a9800260804e0820260800020038000e80082000004104122022022412c0000001041000000000260020a60038038e000000011000011008208204c000000924900000060001a402490000000000940000012000000010410000130004c000000000430c20020029c000380000940000950010410200208004c000000000000000041001000820020000000082082000041040000000000400410009400410000c300302082002400410400208200004a00002002080040041280027000012800000008208204204308000000001001041280000000410400000008610128004a00100104000000000000000010410000000820820130004c002082012480000009a6980012ca0000071c70000e0000001c000040041040000000010010400220228800410410004104101041041000022880400400409410400000000002698000000000000800800810010490009800004004104000200009041001000000000 0x8008208000e000026000000011451000020820904000102082080000000000002080080000000001c000000382002186000012800000008c000041000040020820800000000009c0000000430c20020820804b2ca0000000004a0012800208200000e0003801c00000038e3800070000004e0000269800004e0020809400000004104002500094001380000940000000000000009800264a00004a940000000000000220228800038e0009800000004c001326000000001800000820800804c04c0009c000000000000082080093001041009c1040012820820000000004e104026980000000000009400000000e0003a60000004a0000000208200000000002600298200382082000000000000000009c080000000000940000000000000250000000000000096500001201200020820000013013000000000004e0000200208000038438494004105300000000000000000000000000000000e0003801c0000000000009800000004e0000000000004a0000000000000000e000007041001480000000270000004b2800250000004a000000027041012812800009400254e000000000000012800000000000004a0000000000000000000002002080000000000000000012800000001c01c701301300007007000000000009c000001380000027000000000000000000004a0000000000000138000002700000041041000082087012000000000000004c0000000000000000000000000000000000000980000012000000000000004c0000000070001d280000000000000 0x980000000000000260020820138000000700000000000025000000000000000000000000000000000000000000000000000000000000000000000000000002600000000000000000000000000000070000004e0000000000000000000002700000000000000000000013800000070071c000000000000000000000009400009404e0000000000000000000094000094000000000000000000000000000000000000002700000000000000000000000000000000000000000000000000000000000000000000000000000000000130010530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xa000000180000002800000060000000c0000001800000030000000600000006000000180000002800000050000000a000000140000002800000060000000c000000180000002800000060000000a000000180000003000000050000000c000000180000003000000060000000c000000180000003000000060000000c000000180000003000000060000000c000000180000002800000060000000c000000180000002800000060000000c000000180000003000000060000000c000000180000003000000060000000a000000180000003000000060000000c000000140000003000000050000000a0000001400000030000000500000008000000140000001800000060000000a0000000c0000002000000050000000a0000001800000028000000600000006000000180000002800000050000000c0000000c0000003000000060000000800000018000000300000004000000080000000c00000030000000500000006000000140000003000000030000000c000000100000003000000060000000a0000001800000028000000500000008000000180000002800000060000000c0000000c0000003000000030000000c00000010000000280000006000000060000000c0000002800000060000000c000000140000002800000060000000c000000180000002000000040000000c0000000c0000003000000060000000c00000018000000300000005000000080000001000000018000000600000006000000100000002000000030000000c00000018000000300000003
abbrev q120_p:List (Nat×Nat):=[(647653798,10),(664694823,10),(10385895,9),(654473703,9),(664697280,9)]
abbrev q120_r:=vff 664697319 126359589 11 [39,2496,10223616,17043521,34087042,545392672,654311424] q120_p
abbrev q120_q:=vf3 664697319 0xfffffffffffffffffffffffff 545392672 11 q120_r
abbrev q120_s:=vde (veo q120_t q120_k) 664697319 126359589 0xfffffffffffffffffffffffff 545392672 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_c0:((q120_q.drop 0).take 6).all q120_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_c1:((q120_q.drop 6).take 6).all q120_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_c2:((q120_q.drop 12).take 6).all q120_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_c3:((q120_q.drop 18).take 6).all q120_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_c4:((q120_q.drop 24).take 6).all q120_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_c5:(q120_q.drop 30).all q120_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120_slv:q120_r.all (vde (veo q120_t q120_k) 664697319 126359589 0xfffffffffffffffffffffffff 545392672 11)=true:=vir (veo q120_t q120_k) 664697319 126359589 538337730 0xfffffffffffffffffffffffff 545392672 8 q120_r (by decide +kernel) (vco (xs:=q120_q) (p:=q120_s) (d:=0) q120_c0 (vco (xs:=q120_q) (p:=q120_s) (d:=6) q120_c1 (vco (xs:=q120_q) (p:=q120_s) (d:=12) q120_c2 (vco (xs:=q120_q) (p:=q120_s) (d:=18) q120_c3 (vco (xs:=q120_q) (p:=q120_s) (d:=24) q120_c4 q120_c5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120:V 664697319 126359589 [39,2496,10223616,17043521,34087042,545392672,654311424] 11:=vdP 0xfffffffffffffffffffffffff 545392672 579479649 q120_p (vj q120_k q120_o) (bc (vbP 0x7426836467c88098cc44e5d48e0 q121) (bc (voP q125) (bc (voP q126) (bc (vbP 0xc23c748850954c5ce5d05d35d66da q127) (bc (voP q128) vc))))) q120_slv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q119:V 937393655 394796085 [55,3520,14417920,17043521,34087042,272696336,545392672,922746880] 12:=vaP 0xfffffffffffffffffffffffffffffffffffffff 32 32 [(664697319,12)] (bc (voP q120) vc)
lemma sol3835 : root 3835 := va1 (Ms:=937393655) (Ks:=12) (by decide +kernel) (voP q119)
lemma q132:V 54539059250 2458386480 [50,13107200,838860800,2181562370,17452498960] 7:=vaP 0x7ffffffff 0 0 [] vc
def q131_t:vaa:=(.branch 1426 (.branch 713 (.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (603982080,3,[536872960,603979776])) (.leaf (613416960,3,[545259520,603979776]))) (.branch 93 (.leaf (570427520,3,[536872960,570425344])) (.branch 124 (.leaf (886050048,6,[13631488,282067968,545261568,872415232])) (.leaf (637536678,6,[33554562,33554598,536872992,637534208]))))) (.branch 248 (.branch 186 (.leaf (14159286,6,[524418,4195344,8390710,14155776])) (.branch 217 (.leaf (4719762,5,[18,4195344,4718610])) (.leaf (4719744,3,[524416,4718592])))) (.branch 279 (.leaf (4719744,3,[1152,524416])) (.branch 310 (.leaf (374867350,6,[22,4194304,5767168,34078850,373294096])) (.leaf (5768598,6,[22,4195344,4719762,5767168])))))) (.branch 527 (.branch 434 (.branch 372 (.leaf (5768598,4,[524418,4195350,5767168])) (.branch 403 (.leaf (637536678,6,[38,2470,33554562,536872992])) (.leaf (886050100,6,[13631488,272630800,545261620,872415232])))) (.branch 465 (.leaf (5768598,6,[22,524418,1573254,5767168])) (.branch 496 (.leaf (5768598,5,[22,4195344,5244180,5767168])) (.leaf (1572870,3,[6,524290]))))) (.branch 620 (.branch 558 (.leaf (5768598,6,[524418,4195344,5767168,5768576])) (.branch 589 (.leaf (905973174,6,[54,33554562,536872992,905970704])) (.leaf (639109542,6,[1572864,34078850,536872998,637534208])))) (.branch 651 (.leaf (637534246,5,[536870944,570425378,637534208])) (.branch 682 (.leaf (886574464,6,[524416,14155776,545261568,876610560])) (.leaf (817889280,3,[545259520,805306368]))))))) (.branch 1054 (.branch 868 (.branch 775 (.branch 744 (.leaf (920128896,6,[9963904,14155776,34078848,545261568])) (.leaf (4719744,3,[4195328,4718592]))) (.branch 806 (.leaf (637536678,6,[38,536872992,570427554,637534208])) (.branch 837 (.leaf (570427520,3,[33554560,536870912,570425344])) (.leaf (647498150,6,[9961472,34078850,102236544,637534208]))))) (.branch 961 (.branch 899 (.leaf (920128896,6,[3456,272630784,545261568,906494080])) (.branch 930 (.leaf (637536678,5,[33554562,536872992,570427558,637534208])) (.leaf (919604608,6,[47186048,272630784,545261568,905969664])))) (.branch 992 (.leaf (617614644,6,[4195380,13631488,545261600,603979776])) (.branch 1023 (.leaf (5768598,5,[524418,524438,4195344,5767168])) (.leaf (886050048,6,[13631488,13634816,272630784,545261568])))))) (.branch 1240 (.branch 1147 (.branch 1085 (.leaf (886050048,6,[13631488,545261568,817892352,872415232])) (.branch 1116 (.leaf (5768598,5,[22,524418,5767168,5768208])) (.leaf (613419300,6,[9437184,9437220,545261600,603979776])))) (.branch 1178 (.leaf (647498112,6,[9961472,545261568,613419264,637534208])) (.branch 1209 (.leaf (647498112,5,[9439488,9961472,545261568,637534208])) (.leaf (905973120,6,[33554560,301991040,536872960,905969664]))))) (.branch 1333 (.branch 1271 (.leaf (5768598,6,[22,4195344,4718592,4719762])) (.branch 1302 (.leaf (5768598,6,[22,524290,4195344,5767190])) (.leaf (5768598,5,[22,524290,4195344,5767168])))) (.branch 1364 (.leaf (5768598,5,[22,524418,4195344,4718592])) (.branch 1395 (.leaf (905973142,6,[33554562,268436502,536872960,905969664])) (.leaf (647498150,6,[34078850,546834464,579340454,637534208])))))))) (.branch 2139 (.branch 1767 (.branch 1581 (.branch 1488 (.branch 1457 (.leaf (1572870,3,[524290,1572864])) (.leaf (5768598,5,[22,1430,524418,4195344]))) (.branch 1519 (.leaf (603982116,5,[536872992,603979776,603982080])) (.branch 1550 (.leaf (886050048,6,[13631488,272630784,340788480,872415232])) (.leaf (647498112,6,[34078848,545261568,637534208,637536640]))))) (.branch 1674 (.branch 1612 (.leaf (613419300,6,[9437184,545261600,546310180,603979776])) (.branch 1643 (.leaf (637536678,5,[2470,33554562,536872998])) (.leaf (647498150,6,[38,68157700,546834464,637534208])))) (.branch 1705 (.leaf (919604662,6,[33554562,272630800,545261622,550504480,905969664])) (.branch 1736 (.leaf (374867350,6,[22,5767168,369623170,373294096])) (.leaf (817892352,5,[545261568,805306368,817889280])))))) (.branch 1953 (.branch 1860 (.branch 1798 (.leaf (647498150,6,[34078850,545261606,546834464,637534208])) (.branch 1829 (.leaf (374867350,6,[5767168,5768598,34078850,272630806])) (.leaf (14159286,6,[524418,4195382,8390710,14155776])))) (.branch 1891 (.leaf (613416960,3,[9437184,545259520])) (.branch 1922 (.leaf (872418560,5,[536872960,603982080,872415232])) (.leaf (637536678,6,[38,33554562,100663686,637534208]))))) (.branch 2046 (.branch 1984 (.leaf (1572870,3,[1048580,1572864])) (.branch 2015 (.leaf (637536678,6,[536872992,536872998,570427554,637534208])) (.leaf (905973120,6,[301991040,570427520,905969664])))) (.branch 2077 (.leaf (14159286,6,[54,524418,4195344,8390710,14157856])) (.branch 2108 (.leaf (647498150,6,[34078850,100663686,545261606,637534208])) (.leaf (637536678,6,[33554598,536872992,570427554,637534208]))))))) (.branch 2480 (.branch 2294 (.branch 2201 (.branch 2170 (.leaf (647498112,5,[545261568,546834432,637534208,638058624])) (.leaf (647495718,5,[545259552,638058498,647495680]))) (.branch 2232 (.leaf (613419264,5,[9437184,545261568,613416960])) (.branch 2263 (.leaf (886050100,6,[13631488,272630800,545261600,872415232,872415284])) (.leaf (102236550,5,[6,1572864,34078850,102236160]))))) (.branch 2387 (.branch 2325 (.leaf (570427558,5,[536872992,570425344,570427554])) (.branch 2356 (.leaf (637536678,6,[33554562,570427554,637534208,637534246])) (.leaf (647498112,5,[34078848,100663680,545261568,637534208])))) (.branch 2418 (.leaf (570427554,5,[34,536872992,570425378])) (.branch 2449 (.leaf (637536640,5,[33554560,570425344,570427520,637534208])) (.leaf (14159286,5,[524418,4195344,8390710,14155776,14155906])))))) (.branch 2666 (.branch 2573 (.branch 2511 (.leaf (647498112,6,[545261568,637534208,637536640,638058624])) (.branch 2542 (.leaf (647498112,6,[545261568,546834432,613419264,637534208])) (.leaf (5768598,6,[22,524418,4195344,5767190])))) (.branch 2604 (.leaf (647498112,5,[9961472,545261568,637534208,638058624])) (.branch 2635 (.leaf (637536678,6,[33554562,100663686,637534208,637534246])) (.leaf (637536678,6,[33554562,536872992,637534208,637534246]))))) (.branch 2759 (.branch 2697 (.leaf (886050048,6,[272630784,545261568,872415232,886046720])) (.branch 2728 (.leaf (5768582,5,[6,524418,4195328,5767168])) (.leaf (637536678,6,[33554562,536872992,637534208,637534374])))) (.branch 2790 (.leaf (14159286,6,[54,524418,4195344,12586032,14155776])) (.branch 2821 (.leaf (647498112,5,[34078848,545261568,546834432,637534208])) (.leaf (886050048,6,[13631488,272630784,817892352,872415232])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_o:vz 920128950 378014772 q131_t=true:=by decide +kernel
def q131_k:Nat→List W→Nat:=va0 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x69a01a009a60260006c06db260009a600b00b0cd340340130004d3260009a64d3013000160165934c04c02698098001b01b6c980026011000451269809804c00134c8800229830c00c334d00d34492012009a60009934c04c0260009a64d30134c036036d9b0006c0260009a60030000c98002699a0006802490000001b01b6c5960165934c04d330c00c002cb00b2cdb4036d934c04d3260009a6492012489a602601a6806802400092400b00b2c0060001934c04d336000d9600b00b2c0160165802c02cb005805966c001b009a60260134c04c02490092400b00b2cd3403401a6806800058059649a01a68db40360130004d336d80d804d30134c8800220130004d3004804806db01b00c3000001a6c06c0260000264c30134cd80036d802c02cb0018000600b00b2c01601659a68069a260009a600b00b2c01601658b2c02cb00480480009009000120124806c06db260009a669a01a0088002201248000024000900 0x1a0000008200200000001b020000820000000c41001000100004102000082013000000000005904004002080080000100104080002000000011020800800400010480002080000000300d0000001200000820000810400400020000a604100104000000d8900024020000820002000080000009900004000090000000100104016000001040041208008000000002c080002080000013000009a601200000082002000680000200008200000002c002000081040041020000820000002c00000058000000b00000016040001000240240004c0000009000000000002c03400000068000000080082008008680b400200100004100000d800130000008000200000001300400400013013008200000000400402000002000300000000000d80040041000000060000002c000000580680000000000260010010400000058000000b00000480001001000000004800400410200008201a0000080002001040000020000800 0x20800800820020000040041200008200010010482002001000041006000186410010000020020904c0400260000000080082088000001000041006000180440011448800000000c000010400410410010009820000904c0400200008200c00030c0020020910004402000082600300000080002092000480208000000080086c0160165904004133000000000b0000041001040208008202000082410010408200200082002002400000000000b2c0060000104c04101000041600100104002000080040001004004102400090002600001040040000900024001001048200200006806800008009601a0000041001001000041010400400041001048000000100004100048000001b00000c000000006c000022000022041001040800020802002080008000200800820002002088200208000009a60080082c0100104002000000008008000900000010010400200208020000a621a0080088000001200000024000000 0x618018008260200002002082600000000800800d00000013000000260000004c000000010010412480480260009800100106c880022011000011208008004c00000088002288104004120800820492000009a6000013000000220008a24100104c01001041b000000220008a20000000018000619a000000000000000100106c0820020904c041030c000002c100104820020d904c0410200008264120104898000000a2802802400090000100104000000011440453200008000080082001001040020020800480000400010008200200124804802080082000b00000c300300082002000040041041001040820020011000453208008000c3003008800000110004510000000004100100000000010400400260000004000104c8000208002c00000000000000a00a2800600619040041a0200008200b000000120124802c0000000000000000000001200048040041b200008204100100000000000000000000000000 0x68000000980000000600618260000a600b00000d34000013000013260000264c1001000160005930000002608008001b00000980000000000000260000004c00004c0000000030c00003400000000000000000000013040040260000004c000000020020d8000000026000000000000009800000000000000000000001b00000410010593000000000000002c800820834020813000000000000004800000098002601a000000000000000080082000000001300000036000000009000000160000002c000b004804926c0000009800000130000002400000000b00820d000000104004000058000048000000d80000013000000360800804c000000000000013000000000000004100100000000001a200200000000004c000000d800104002c02c00000000000b0000001600001a000000200008200000000001600000104004100000000000000000000000006c0000260000006800000000000000000000000000000 0x6c0000000000000000000000000000000000000000000000000000000000000000000000000001b00104000000000000000000000000000000000000000000000034000034000000000000000000000000000000000000000036020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2002080000000000000000000000000000000000000000000000000000000000000000000000 0xc000000140000003000000060000000a000000180000003000000060000000a000000180000003000000060000000a000000140000002800000050000000c000000140000002800000060000000a000000140000002800000060000000c0000001800000030000000600000006000000180000002800000030000000c000000180000003000000050000000c000000180000003000000050000000c000000180000003000000050000000a0000000c0000003000000060000000a000000140000003000000060000000c000000140000003000000060000000a000000180000003000000050000000c000000180000002800000060000000c0000000c0000003000000030000000c0000000c0000003000000050000000c000000180000003000000030000000a00000018000000300000006000000080000001800000030000000300000006000000140000003000000060000000c0000000c000000180000003
abbrev q131_p:List (Nat×Nat):=[(647498150,8),(920128896,8)]
abbrev q131_r:=vff 920128950 378014772 10 [54,14155776,34078850,272630800,545261600,905969664] q131_p
abbrev q131_q:=vf3 920128950 0xfffffffffffffff 2080 10 q131_r
abbrev q131_s:=vde (veo q131_t q131_k) 920128950 378014772 0xfffffffffffffff 2080 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_c0:((q131_q.drop 0).take 6).all q131_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_c1:((q131_q.drop 6).take 6).all q131_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_c2:((q131_q.drop 12).take 6).all q131_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_c3:((q131_q.drop 18).take 6).all q131_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_c4:((q131_q.drop 24).take 6).all q131_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_c5:(q131_q.drop 30).all q131_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131_slv:q131_r.all (vde (veo q131_t q131_k) 920128950 378014772 0xfffffffffffffff 2080 10)=true:=vir (veo q131_t q131_k) 920128950 378014772 542114178 0xfffffffffffffff 2080 7 q131_r (by decide +kernel) (vco (xs:=q131_q) (p:=q131_s) (d:=0) q131_c0 (vco (xs:=q131_q) (p:=q131_s) (d:=6) q131_c1 (vco (xs:=q131_q) (p:=q131_s) (d:=12) q131_c2 (vco (xs:=q131_q) (p:=q131_s) (d:=18) q131_c3 (vco (xs:=q131_q) (p:=q131_s) (d:=24) q131_c4 q131_c5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q131:V 920128950 378014772 [54,14155776,34078850,272630800,545261600,905969664] 10:=vdP 0xfffffffffffffff 2080 2210 q131_p (vj q131_k q131_o) (bc (vbP 0x7421036456865887097cc6948957576588db8dd89e q132) (bc (vbP 0x7425c52c67485c92cb7cc7148957d88db8e0 q132) vc)) q131_slv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q130:V 1056444350 512232500 [62,16252928,34078850,136315400,272630800,545261600,1040187392] 11:=vaP 0x7ffffffffffffffffffffffff 32 32 [(920128950,11)] (bc (voP q131) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q129:V 67628437438 11249650740 [62,16252928,1040187392,2181562498,8726249992,17452499984,34904999968,66571993088] 12:=vaP 0xfffffffffffffffffffffffffffffffffffffff 32 32 [(1056444350,12)] (bc (voP q130) vc)
lemma sol3837 : root 3837 := va1 (Ms:=67628437438) (Ks:=12) (by decide +kernel) (voP q129)
lemma sol3838 : root 3838 := va1 (Ms:=50175934510) (Ks:=10) (by decide +kernel) (vbP 0x1c22432842c628a59571b8a1 q70)
lemma q134_b:V 15036055567 10737942532 [14,3670016,2148007938,8592031752,15032385536] 6:=vaP 0xffffff 0 0 [] vc
lemma q134:V 2214059311118 10737942532 [14,3670016,2148007938,8592031752,15032385536] 6:=vbP 0xa41 q134_b
lemma q135_b:V 1835039 524301 [7,262153,524290,1835008] 5:=vaP 0xffff 0 0 [] vc
lemma q135:V 2267744567303 68720001029 [7,524290,1835008,68719738881] 5:=vbP 0xa45904 q135_b
def q133_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (204,3,[12,136])) (.leaf (204,3,[136,192]))) (.branch 93 (.leaf (1835783,5,[7,524290,786691,1835008])) (.leaf (3670542,4,[14,524290,2097160])))) (.branch 186 (.branch 155 (.leaf (989,4,[136,208,704])) (.leaf (413,3,[136,144]))) (.branch 217 (.leaf (989,5,[13,136,273,781])) (.leaf (989,5,[13,136,208,465])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q133_o:vz 3933183 524709 q133_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q133_b:V 3933183 524709 [15,240,262417,524322,2097288,3932160] 9:=vdP 0xffffffffffff 8521760 9320674 [(3670766,7),(989,6),(887,6),(1835783,6)] (vj (van q133_t) q133_o) (bc (vbP 0x7c6807848a4a q134) (bc (vbP 0xc24854c7508909a4a514 q135) (bc (vbP 0x4854c6507909a4a q135) (bc (vbP 0x909a4a q135) vc))))
lemma q133:V 2283852791823 79457419269 [15,3932160,2148007938,8592031752,16106127360,69793480705] 9:=vbP 0xa4a9098488077c6785 q133_b
lemma q137_b:V 1599 1045 [25,524,1072,1538] 6:=vaP 0xffff 0 0 [] vc
lemma q137:V 105759274698264 35253091566608 [68719476760,137438955008,35184372089352,70368744178704] 6:=vbP 0xb86b43942901 q137_b
def q136_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (1824,3,[1280,1536])) (.leaf (28719,5,[7,4111,20493,28672]))) (.branch 93 (.leaf (12328,3,[8224,12288])) (.branch 124 (.leaf (24998,5,[390,8354,24582])) (.leaf (90678,4,[22,8226,90640]))))) (.branch 217 (.branch 186 (.leaf (28719,5,[7,4105,8226,28672])) (.leaf (28719,5,[7,40,4105,8226]))) (.branch 248 (.leaf (1974,5,[22,162,1408,1552])) (.branch 279 (.leaf (28719,5,[7,8226,24608,28672])) (.leaf (1974,5,[22,1408,1558,1812]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q136_o:vz 96255 5173 q136_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q136_b:V 96255 5173 [23,1472,4169,8354,67088,94208] 9:=vdP 0x3fffffffffffff 2080 2210 [(28719,7),(1974,7)] (vj (van q136_t) q136_o) (bc (vbP 0x10124228324490634a30b94db4eb8f965ba6bae q137) (bc (vbP 0xc2903946b48b89b4aba6bae q137) vc))
lemma q136:V 755914339799 137438958613 [23,1472,94208,68719480897,137438961794,549755880464] 9:=vbP 0x9ca946904 q136_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q139_b:V 50175938559 10981214244 [46,2944,12058624,771751936,2181562499,8726250008,34905000032,49392123904] 11:=vaP 0xfffffffffffffffffffffffffffffffffff 32 33 [(647499239,10)] (bc (vbP 0x3417426836463874487c980b8cc38e80f8125d48e08e1 q121) vc)
lemma q139:V 3761027681198 10981214244 [46,2944,12058624,771751936,49392123904,139620515970,283604156936,1134416627744] 11:=vbP 0xa4ba07985941 q139_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q138_b:V 67628466175 11249650740 [62,3968,16252928,1040187392,2181562499,8726250056,17452504080,34905008160,66571993088] 12:=vaP 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 [(50175962095,12)] (bc (vbP 0x941987a0ea4f q139) vc)
lemma q138:V 4328235995070 11249650740 [62,3968,16252928,1040187392,66571993088,139620515970,283604156936,567208313872,1134416627744] 12:=vbP 0xa4fa0e9cd987941 q138_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839:root 3839:=vao 3839 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2351498264590,2347200151556,8),(2283852791823,79457419269,9),(3435983800704,2199032170496,7),(3436621332480,3298644459520,7),(2780999188510,560493756436,9),(755914339799,137438958613,9),(2611343785998,274878431236,7),(3477413560358,1101759774756,8),(4328235995070,11249650740,12)]) (by decide +kernel) (bc (vbP 0x1035958a1 q76) (bc (voP q133) (bc (vbP 0x30840944c44d451a13a14595957a58a59a1d95ea66 q14) (bc (vbP 0x50868ba4c5d4757a18a1aa1d95ea66a69 q27) (bc (vbP 0x10159389f9e5 q133) (bc (voP q136) (bc (vbP 0x1821c32c42c84cd54e51255595f9a0a64 q2) (bc (vbP 0x1c22432867488caa0ba0c694816a578d8a1a81ea20a61a22963a64a66 q60) (bc (voP q138) vc))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q142:V 50163878784 10972301312 [771751936,2181038208,4362076416,8724152832,49392123904] 8:=vaP 0xfffffffff 32 32 [(41439725952,8)] (bc (vbP 0x30840944c68d8118127538d781865975a8db7dd8de8208e1 q14) vc)
lemma q144:V 1863687 528389 [7,532482,1064964,1835008] 5:=vaP 0xfffff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q143:V 38177484800 2206732288 [143360,587202560,1090785280,2181570560,37580963840] 8:=vaP 0xfffffffff 133152 145569 [(596520960,7),(37590282240,6),(35995779072,5)] (bc (voP q24) (bc (vbP 0x4c13427c35cd44e8cf4d25d47957df8e0 q144) (bc (vbP 0x60d7914927538d779e q13) vc)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q141:V 55616474355 2466253873 [51,3264,855638016,1090519105,17448305680,34896611360] 10:=vaP 0x7fffffffffffffff 545392672 595990625 [(20719862995,9),(38168168675,9),(54760836339,9),(55616474304,9),(54525952050,7)] (bc (vbP 0x4c15425855c76c874b6546d77d885971a75d89e8df8608a2 q71) (bc (vbP 0x2412824c654728828a7cb64c7d479761879979a85e89f8a28e3 q73) (bc (vbP 0x2012426456866c78887898ca74b7cc79b79c8de81f8e08e28e3 q142) (bc (vbP 0x30734844b48c48d74e8d27536547d88d971a89e89f8e08e3 q143) (bc (vbP 0x30234544644d74e8d28d36547d875971a8dd89e8e08e3 q24) vc)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q140:V 59978550775 2533362741 [55,3520,922746880,1090519105,4362076420,17448305680,34896611360] 11:=vaP 0x7ffffffffffffffffffffffff 32 32 [(55616474355,11)] (bc (voP q141) vc)
lemma sol3935 : root 3935 := va1 (Ms:=59978550775) (Ks:=11) (by decide +kernel) (voP q140)
lemma sol3951 : root 3951 := va1 (Ms:=42530402343) (Ks:=10) (by decide +kernel) (vbP 0xc23ce6da860 q87)
lemma sol3959 : root 3959 := va1 (Ms:=63265312384) (Ks:=10) (by decide +kernel) (vbP 0x7428c45c52c67488ca5cb7148967dc q46)
lemma sol3963 : root 3963 := va1 (Ms:=28998219456) (Ks:=10) (by decide +kernel) (vbP 0x1c72c834a4cb7cc4cd44e4105918928935d45968587df8e0 q93)
lemma sol3965 : root 3965 := va1 (Ms:=54774414528) (Ks:=10) (by decide +kernel) (vbP 0x40758888a88b88c48e7907917927935d48d68d78988a08a2 q0)
lemma sol3966 : root 3966 := va1 (Ms:=24696157655) (Ks:=10) (by decide +kernel) (vbP 0x1010c21431453c744848954b54d58e5cf4504915965d789f8608e18e3 q95)
lemma q146_b:V 53700198403 2156396545 [13107200,17184063489,34368126976,53687091200] 6:=vaP 0xffff 0 0 [] vc
lemma q146:V 2802479267840 551912210432 [13107200,34368126976,53687091200,566939877376] 6:=vbP 0xa429c1 q146_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q145_b:V 54539059203 2458386433 [13107200,838860800,17452498945,34904997888,53687091200] 8:=vaP 0x3fffffff 133152 145633 [(53700198403,7),(19629342723,5),(306708483,5)] (bc (vbP 0x9c1a42 q146) (bc (vbP 0x811427036468897cc89a71b7dd89e q62) (bc (vbP 0x811427036465894cc59469a71b75d q62) vc)))
lemma q145:V 2803318128640 552214200320 [13107200,838860800,34904997888,53687091200,567208312832] 8:=vbP 0xa429c1 q145_b
lemma q148_b:V 159871 4197 [39,4105,16404,131168,159744] 6:=vaP 0x3fffffff 0 0 [] vc
lemma q148:V 1305670217767 1099511631909 [39,159744,68719480833,137438969860,1099511758880] 6:=vbP 0xa07945904 q148_b
lemma q149_b:V 587202607 50331689 [35,16777221,536870952,587202560] 5:=vaP 0x7fff 0 0 [] vc
lemma q149:V 1168818307107 1099561959457 [35,587202560,68736253953,1100048498720] 5:=vbP 0xa04903 q149_b
def q147_t:vaa:=(.branch 62 (.branch 31 (.leaf (570425378,3,[536870944,570425344])) (.leaf (28703,3,[7,4105,28692]))) (.branch 93 (.leaf (135240,3,[131136,135168])) (.branch 124 (.leaf (570425378,3,[33554434,570425344])) (.leaf (28703,3,[7,4105,16404,28672])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q147_o:vz 654471295 117444709 q147_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q147_b:V 654471295 117444709 [39,159744,16781321,67125268,537002080,654311424] 9:=vdP 0xffffffffffffff 133152 145570 [(587345992,7),(159871,7),(637534326,6)] (vj (van q147_t) q147_o) (bc (vbP 0x74460560744a30b44d44e912959b5ab9eb65b66 q137) (bc (vbP 0x904945a07 q148) (bc (vbP 0x81605907699a1ba25 q149) vc)))
lemma q147:V 1306324529191 1099629072421 [39,159744,654311424,68736258049,137506078724,1100048629792] 9:=vbP 0xa07945904 q147_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967:root 3967:=vao 3967 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2748784051411,2748779594769,8),(2803318128640,552214200320,8),(2817498547411,2199023256593,7),(2817503528128,68720002048,7),(2817498625235,2267742737425,8),(2542623522827,274878431233,7),(2405183549440,137439481856,7),(1306324529191,1099629072421,9),(3367850881059,59248673,9)]) (by decide +kernel) (bc (vbP 0xc15824844c55477c884b8938547d78608a29e6 q76) (bc (voP q145) (bc (vbP 0x3014024454875885cb491912a58919a5d9dea68 q14) (bc (vbP 0x5874882cb4cc4cd58e4924d35949df920a649e5 q2) (bc (vbP 0x4414824c55c760864b64d5ce7516129d3914a5891991a9de9df920a649e5 q143) (bc (vbP 0x1811c22c44875484cc48d4ce55291f9a0a64 q2) (bc (vbP 0x4875084cc38e48f49251391f960a64 q2) (bc (voP q147) (bc (vbP 0x814824c35c638d90ea4fa1251369969aa60921a24a65a69 q121) vc))))))))))
lemma sol3999 : root 3999 := va1 (Ms:=61218463296) (Ks:=10) (by decide +kernel) (vbP 0x3c744840a30b44c84d8ce8907918d25535d45968e0 q68)
lemma sol4015 : root 4015 := va1 (Ms:=46903590955) (Ks:=10) (by decide +kernel) (vbP 0x10159371989f q46)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q151:V 61218463296 8598330368 [3648,233472,8592065024,17184130048,34368260096,61203283968] 9:=vaP 0x7fffffffffffff 32 32 [(61218459648,9)] (bc (vbP 0x3c744840930c84d8ce88f4517927938568d789885f8a08e18a28e3 q41) vc)
def q150_t:vaa:=(.branch 1271 (.branch 620 (.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (36870,3,[6,32772])) (.leaf (10486020,3,[260,2097156]))) (.branch 93 (.leaf (15110534,6,[167936,2129924,4194694,8519936])) (.branch 124 (.leaf (6657625,6,[25,102400,2131528,4260880])) (.leaf (36870,3,[32772,36864]))))) (.branch 217 (.branch 186 (.leaf (13049282,6,[200704,4261250,8521984,8523072])) (.leaf (6657734,6,[134,66560,102400,2130436]))) (.branch 248 (.leaf (14942655,5,[57,2097164,4194710,12583350])) (.branch 279 (.leaf (170822,6,[262,33284,133376,168198])) (.leaf (6657734,6,[102534,104000,2130436,4260992])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (10918505,6,[41,167936,2132552,8521760])) (.leaf (8785920,3,[135168,8519680]))) (.branch 403 (.leaf (137280,3,[133120,135168])) (.branch 434 (.leaf (14942655,5,[57,390,2097164,8388896])) (.leaf (13048945,6,[200753,203840,4260880,8521760]))))) (.branch 527 (.branch 496 (.leaf (13049282,6,[200704,203840,4261250,8521984])) (.leaf (8788032,5,[2112,137280,8521728]))) (.branch 558 (.leaf (6656159,6,[25,102400,2129932,4259990])) (.branch 589 (.leaf (6656159,6,[102425,102534,2129932,4259984])) (.leaf (14946303,6,[57,390,2097676,8392544,12586416]))))))) (.branch 930 (.branch 775 (.branch 682 (.branch 651 (.leaf (4527298,5,[1218,69762,4260992])) (.leaf (14680509,4,[388,2097164,8388921]))) (.branch 713 (.leaf (8786178,5,[258,8519936,8651010])) (.branch 744 (.leaf (13046195,6,[200704,200753,4260242,8519968])) (.leaf (2201152,3,[66560,2131520]))))) (.branch 837 (.branch 806 (.leaf (10486020,3,[260,8388864])) (.leaf (70720,3,[66560,69632]))) (.branch 868 (.leaf (13048945,6,[200704,4260880,8521777,8522848])) (.branch 899 (.leaf (10748207,6,[41,303,2097164,8388896])) (.leaf (8785920,3,[135168,266240])))))) (.branch 1085 (.branch 992 (.branch 961 (.leaf (6657734,6,[102400,104000,2130436,4260998])) (.leaf (6657734,6,[102400,102534,2131524,4260992]))) (.branch 1023 (.leaf (15179328,5,[233472,2396736,10653248])) (.branch 1054 (.leaf (13046195,6,[200704,4260242,8519968,8519985])) (.leaf (1668,3,[132,516]))))) (.branch 1178 (.branch 1116 (.leaf (6657600,4,[2200064,4260864,4526080])) (.branch 1147 (.leaf (2396175,6,[15,36864,36870,2129932])) (.leaf (14979462,4,[36864,2129924,6324614,12583302])))) (.branch 1209 (.leaf (8788065,6,[2112,2145,135168,8521760])) (.branch 1240 (.leaf (12918259,6,[386,3136,69632,4261008,8390961])) (.leaf (36879,5,[32780,36864,36870])))))))) (.branch 1922 (.branch 1581 (.branch 1426 (.branch 1333 (.branch 1302 (.leaf (13045809,5,[200704,4259856,4526080,8519712])) (.leaf (6657734,6,[134,1600,102400,266306,2130436]))) (.branch 1364 (.leaf (8785920,3,[8519680,8650752])) (.branch 1395 (.leaf (13049282,6,[201090,203840,4260992,8521984])) (.leaf (6389916,5,[98328,98436,2129932]))))) (.branch 1488 (.branch 1457 (.leaf (14942655,6,[57,2097164,4194710,8388896])) (.leaf (6656159,6,[25,2129932,4259990,4296854]))) (.branch 1519 (.leaf (6657600,4,[102400,2131520,4260864])) (.branch 1550 (.leaf (15175680,5,[233472,10649600,12779520])) (.leaf (10918505,6,[167936,2132552,8521760,10652265])))))) (.branch 1736 (.branch 1643 (.branch 1612 (.leaf (6657734,6,[134,99840,102400,2130436])) (.leaf (13048896,6,[3136,200704,4260864,8521728]))) (.branch 1674 (.leaf (13048896,5,[200704,4260864,4526080,8521728])) (.branch 1705 (.leaf (6657625,6,[25,102400,4260880,4526097])) (.leaf (13045760,5,[200704,4259840,4526080]))))) (.branch 1829 (.branch 1767 (.leaf (14946303,6,[390,3648,2097676,8390969,12586416])) (.branch 1798 (.leaf (6657734,6,[1600,102400,102534,2130436,6391428])) (.leaf (14946303,6,[390,3648,2097676,8390969,12586425])))) (.branch 1860 (.leaf (6657600,5,[1600,102400,2130432,2396736])) (.branch 1891 (.leaf (13049282,6,[200704,4261250,8523072,8591616])) (.leaf (10918505,6,[167936,2132585,2267720,8521760]))))))) (.branch 2232 (.branch 2077 (.branch 1984 (.branch 1953 (.leaf (10750831,6,[41,262,2099788,8390944])) (.leaf (6656159,6,[102400,2129932,4259990,6656134]))) (.branch 2015 (.leaf (6657625,6,[25,2131528,2200072,4260880])) (.branch 2046 (.leaf (6657625,6,[25,1600,102400,2130440,4260880])) (.leaf (10486061,5,[260,8388896,10486060]))))) (.branch 2139 (.branch 2108 (.leaf (10915840,5,[167936,2129920,2396160])) (.leaf (70737,5,[66576,69632,70720]))) (.branch 2170 (.leaf (104134,6,[33284,66688,102400,102534])) (.branch 2201 (.leaf (6623391,6,[25,134,69632,2097164,4259984])) (.leaf (10748207,6,[41,262,8388896,10486060])))))) (.branch 2387 (.branch 2294 (.branch 2263 (.leaf (104134,6,[33284,66688,102400,104000])) (.leaf (10916102,6,[262,2129924,2265092,8519936,8556800]))) (.branch 2325 (.leaf (6657625,6,[102400,2130457,2131528,4260880])) (.branch 2356 (.leaf (6657625,6,[1600,2130457,2200072,4260880])) (.leaf (6657734,6,[134,1600,102400,2130436,4260992]))))) (.branch 2480 (.branch 2418 (.leaf (13048896,6,[3136,200704,8521728,8788032])) (.branch 2449 (.leaf (10916102,6,[167936,168198,2129924,10649860])) (.leaf (104134,6,[134,33284,66688,102400])))) (.branch 2511 (.leaf (15176070,6,[2129924,4260230,6525318,8519936])) (.branch 2542 (.leaf (303,5,[262,288,300])) (.leaf (6555359,6,[159,1734,2097676,4195472])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_o:vz 15179775 8395829 q150_t=true:=by decide +kernel
def q150_k:Nat→List W→Nat:=va0 0x400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1901b7c000009780e7918600032d8c029a44180638e20006596c600cb2cb2019659640534883000196c60148025e0194427c000cb6300011451014d2000028004b4032cb2c8065965900cb213e02902dbc0534d3480c71dc200cb2c8003903ffc032cb6300e40fff018e2000019659640638e2000c71c4000cb2d8c029a69a4073c8000065964000cb213e039006fc030c04e00c71dc2010c200001965b1806388188000900f018a3be60218618407248c30024900f00cb2c8000001a1006388d980e79e4000cb2d8c01965b18043080000a4012f018e38e200045100050008200219640018e23660218440807000de804514c201c81ffe0196427c032c84f80861840018e3b84031c71c407200df80021840010c2000029a69a4032cb6300029b4601c8037e01965b180638ee10000900600cb2cb2039a4618050008200009006 0x27c0000083002080040000010c000a400000006200000008600000c800006400000000830000820400000052000000640004102000104100005200000000410000000c8000001900032000000000a400148000003100000000c80000006180000320000001860006200000000064001880000000c400000010c000a4000001c8000001900000000032000000e4000c00c00031182010400000000021800188000000800c000003040000210000048000000000f004324000000021000188000003900000032000000640000010800000000290006200000041000000008200010400000620000000040800000c2000004c20000007200064064000000c8000084000062000000c40c4000001c8002080000042000000000a4000c84300000106000000720000021800188000000800400000032000a4000000008200000006 0x1b1800000900041018600010408000a441800188000000064000410432008208640104002000104800000020c00000218000824000011000004100000200048000003200020864800410018000004180104534804105820003200000003900000c80000000e40008200000006400002082000003100000030c00008229200514000002086400041001800800030000c04200031c4001080000000019000208008000090000000188000002184010400200009000008208000000081002080c9002492400003210c0006590000208000000012f008208200004400004000800020864000062062020804000100006000110820000030c00064218000c8000002184000063880000c710000000c30002100001040000000a4000000cb2000008204004000180004100002082c1000090000003200000820010010000200008004 0x800830000009600639186000209000082001004104000001900000432410008219200114802000190000100024000044000000c8000001144000492000028004b0000c800002192080082012c008029300114d2400820d400041040000800830000c8430020020c008a20000104104002288000041040000032000020820800618000004104000082012c010006580104006004104800000000000064000022880000009006000220000008400003040c300009006008a200000000000041009000a28e4000410c880082081000000000020000c01041062000000000000000000000000082032402100408040009c80410480004004180082003001040060082080000820b040104104001000060000000000000000008229200104102000209000080032c0006400004104800000000000410c9001000618000000000000000 0x100124000000000082010000032000028a04100430c200020820400820820010410400410080000196400140025800800030000c84300000000000000000000000001041040041041000cb210c0200248004104100083190000492480020024e4010410200800939000000000114404404104000082080000410408028a29a40000000000000000083212c020004800000000008209000000000000104108041001000000000008209200208208006000c30020800c00000000000000000410098800000000082090001041218000000000800120010418c000000000000000000000000010402400000000000000000000000001001ec001040240020804b00000000010412000208208004000900000000000000000020820800208240000291060180036c0082081004106a0000000000082082002080400000000000000000 0x410480000000000000000004148800000000000000000010402400000000000000000000000000000000020820800000000000000000000000000000000000000000000000030036e4030c34200c00db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208100000000000000000100126200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001801b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x180000002800000060000000c000000180000003000000060000000c000000180000003000000060000000c000000180000003000000050000000a000000140000003000000060000000c000000180000003000000060000000a000000180000003000000060000000a000000180000002800000060000000c000000180000002800000040000000c0000001800000028000000600000006000000180000002800000050000000c00000018000000200000006000000080000000c0000003000000050000000c000000180000001800000060000000c0000000c0000001800000030000000c000000140000002000000050000000c000000180000003000000050000000c0000001800000028000000300000006000000180000003000000060000000a000000180000003000000030000000c00000018000000180000003
abbrev q150_p:List (Nat×Nat):=[(15179718,10),(6657759,9),(10916143,9),(13048945,8),(13049282,8)]
abbrev q150_r:=vff 15179775 8395829 11 [57,390,3648,233472,2130444,4261008,8522016] q150_p
abbrev q150_q:=vf3 15179775 0xffffffffffffffffffffffff 545392672 11 q150_r
abbrev q150_s:=vde (veo q150_t q150_k) 15179775 8395829 0xffffffffffffffffffffffff 545392672 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_c0:((q150_q.drop 0).take 6).all q150_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_c1:((q150_q.drop 6).take 6).all q150_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_c2:((q150_q.drop 12).take 6).all q150_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_c3:((q150_q.drop 18).take 6).all q150_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_c4:((q150_q.drop 24).take 6).all q150_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_c5:(q150_q.drop 30).all q150_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_slv:q150_r.all (vde (veo q150_t q150_k) 15179775 8395829 0xffffffffffffffffffffffff 545392672 11)=true:=vir (veo q150_t q150_k) 15179775 8395829 6783946 0xffffffffffffffffffffffff 545392672 8 q150_r (by decide +kernel) (vco (xs:=q150_q) (p:=q150_s) (d:=0) q150_c0 (vco (xs:=q150_q) (p:=q150_s) (d:=6) q150_c1 (vco (xs:=q150_q) (p:=q150_s) (d:=12) q150_c2 (vco (xs:=q150_q) (p:=q150_s) (d:=18) q150_c3 (vco (xs:=q150_q) (p:=q150_s) (d:=24) q150_c4 q150_c5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q150_b:V 15179775 8395829 [57,390,3648,233472,2130444,4261008,8522016] 11:=vdP 0xffffffffffffffffffffffff 545392672 596519073 q150_p (vj q150_k q150_o) (bc (vbP 0x7828438888c9 q151) (bc (vbP 0x3414424c35c47857c784888a8cb4cd5ce8905518928935d47d689785f8608e2 q79) (bc (vbP 0x1811c22c33444c63c744878930c78e7d07938d67d88df q1) (bc (vbP 0x14110338750b60c5cd58f691492695757 q118) (bc (vbP 0x3423874c850978b7cc38e8114927d48d781f820 q37) vc))))) q150_slv
lemma q150:V 61218463353 8598330417 [57,3648,233472,8592065032,17184130064,34368260128,61203283968] 11:=vbP 0x8c9888843782 q150_b
lemma sol4023 : root 4023 := va1 (Ms:=61218463353) (Ks:=11) (by decide +kernel) (voP q150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q153:V 10385895 8919077 [39,2496,532610,1065220,8521760,10223616] 9:=vaP 0x7fffffffffffffff 32 32 [(9320675,9)] (bc (vbP 0x40158260664770874c4cd58e71159271465771871971a75d q23) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q154:V 14114165 8395829 [53,3392,1065220,4260880,8521760,13893632] 9:=vaP 0xffffffffffffffff 32 32 [(13048945,9)] (bc (vbP 0x4c15456466c770b74c7cd8518928d36d68d77d875c7dd89e8a08a28e3 q71) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q155:V 14646720 8920064 [3520,532608,1065216,4260864,8521728,14417920] 9:=vaP 0x3ffffffffffff 32 32 [(10385856,9)] (bc (vbP 0x40758860970c4cd74e78f5917528948d58988998df q86) vc)
lemma q156:V 228855 7221 [55,3520,8322,16644,66576,133152] 8:=vaP 0xffffffffffffff 0 0 [] vc
lemma q157:V 6125015 529429 [23,94208,266305,532610,1065220,6029312] 8:=vaP 0xfffffffffffffff 0 0 [] vc
def q152_t:vaa:=(.branch 527 (.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (145600,3,[10432,133120])) (.leaf (8785920,3,[8519680,8650752]))) (.branch 93 (.leaf (14114112,5,[3392,4160,8521728,13960192])) (.leaf (162279,6,[39,10690,16644,133152])))) (.branch 186 (.branch 155 (.leaf (13048896,6,[3136,137280,8521728])) (.leaf (162279,5,[10690,10727,16644,133152]))) (.branch 217 (.leaf (9320640,6,[2240,266304,8521728,9175040])) (.leaf (95703,6,[23,9666,26054,66576]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (9320640,6,[8521728,8785920,9175040])) (.leaf (162240,5,[2496,141440,149760]))) (.branch 341 (.leaf (95703,5,[9666,9687,16644,66576])) (.leaf (162279,5,[39,10690,16644,133152,141794])))) (.branch 434 (.branch 403 (.leaf (162279,6,[39,10690,133152,145635])) (.leaf (29127,3,[8642,8647,16644]))) (.branch 465 (.leaf (13578291,6,[51,798723,9052194,13369344])) (.branch 496 (.leaf (70720,3,[1088,66560])) (.leaf (5059776,6,[532608,4260864,4980736,4981952]))))))) (.branch 775 (.branch 651 (.branch 589 (.branch 558 (.leaf (70720,3,[1088,4160])) (.leaf (5059776,6,[77824,532608,4260864,4980736]))) (.branch 620 (.leaf (203840,5,[3136,133120,137280])) (.leaf (1863687,6,[532482,1064964,1835008,1835015])))) (.branch 713 (.branch 682 (.leaf (1863687,6,[532482,1835008,1835015,1851399])) (.leaf (162240,5,[2496,12480,141440]))) (.branch 744 (.leaf (95703,5,[9666,9687,26054,66576])) (.leaf (9318435,6,[143360,532482,8519712,9175040]))))) (.branch 899 (.branch 837 (.branch 806 (.leaf (14110720,5,[1331200,9584640,13893632])) (.leaf (14634240,3,[527616,8521728,14106624,14484480]))) (.branch 868 (.leaf (9320640,6,[534720,798912,9175040])) (.leaf (6124992,6,[1472,79040,532608,4260864])))) (.branch 961 (.branch 930 (.leaf (13581504,5,[135168,535744,8521728,13435904])) (.leaf (1863687,6,[7,532482,1597446,1835008]))) (.branch 992 (.leaf (95703,6,[23,9666,16644,66576])) (.branch 1023 (.leaf (798720,3,[532480,786432])) (.leaf (87360,5,[1344,16640,83200]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q152_o:vz 14646775 8920117 q152_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q152:V 14646775 8920117 [55,3520,532610,1065220,4260880,8521760,14417920] 11:=vdP 0x7ffffffffffffffffffffffff 34905131040 37086697569 [(10385895,10),(14114165,10),(14646720,10),(228855,9),(6125015,9),(13578291,9)] (vj (van q152_t) q152_o) (bc (voP q153) (bc (voP q154) (bc (voP q155) (bc (voP q156) (bc (vbP 0x10140734838930b593 q157) (bc (vbP 0x6016427457864cd64e7d16526148d761879a79e8df8e0 q143) vc))))))
lemma sol4027 : root 4027 := va1 (Ms:=14646775) (Ks:=11) (by decide +kernel) (voP q152)
lemma sol4029 : root 4029 := va1 (Ms:=869010675) (Ks:=10) (by decide +kernel) (vbP 0x81207513699 q131)
lemma sol4030 : root 4030 := va1 (Ms:=46903590955) (Ks:=10) (by decide +kernel) (vbP 0x1c12422842c624828a59371989f q70)
def q158_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (5186,3,[1026,1088])) (.leaf (79040,4,[8320,66560,77824]))) (.branch 93 (.leaf (203846,5,[3142,66562,133124,134212])) (.leaf (208903,5,[139269,196614,208896])))) (.branch 186 (.branch 155 (.leaf (13045766,4,[200704,8519684,12910594])) (.leaf (9318405,5,[12289,143360,532481,8519684]))) (.branch 217 (.leaf (9318405,5,[143360,532481,8519684,9175040])) (.branch 248 (.leaf (9318405,5,[143360,266240,8519684,9175040])) (.leaf (203846,5,[3136,66562,133124,200704]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q158_o:vz 13581511 8920068 q158_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q158_b:V 13581511 8920068 [3264,208896,532609,4260866,8521732,13369344] 9:=vdP 0x3fffffffffffff 2080 2210 [(203846,7),(9318405,7)] (vj (van q158_t) q158_o) (bc (vbP 0xc21034442c524740a90c94db51b92ba6bae q137) (bc (vbP 0xc11034445c534a4cb34d4ce912953b54b98ba5ba6 q137) vc))
lemma q158:V 1718000499904 1099520547840 [3264,208896,13369344,68720009344,549760074752,1099520149504] 9:=vbP 0xa039c2901 q158_b
lemma q160_b:V 587345983 50335777 [35,143360,33562630,537002024,587202560] 6:=vaP 0x7ffffffff 0 0 [] vc
lemma q160:V 3367841706019 50335777 [35,143360,587202560,68753039362,1100048629792] 6:=vbP 0xa45a04903 q160_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q159_b:V 596521023 59248673 [35,143360,9175040,34086918,545390632,587202560] 9:=vaP 0xffffffffffffff 8521760 9050209 [(596520988,8),(596377663,8),(9318463,8),(587345983,7)] (bc (vbP 0x3423434441453063cd4505536547566186d9 q91) (bc (vbP 0x341143384445346513654755618699 q20) (bc (vbP 0x3c14425433446453066cd5506527536d4656658 q91) (bc (vbP 0x903a04a45 q160) vc))))
lemma q159:V 3367850881059 59248673 [35,143360,9175040,587202560,68753563650,1100057018400] 9:=vbP 0xa45a04903 q159_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031:root 4031:=vao 4031 6 [63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816] (fun w : Nat => if w = 2181570690 then 70901047426 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(618480350400,618475820032,8),(2817498625216,68719481856,7),(2542623522827,274878431233,7),(3367263537344,2199032170496,7),(3849112783936,3298820099072,7),(3367263535139,2267751645217,7),(2405183549440,137439481856,7),(3367850737664,3298594127872,7),(2817503604755,549756342289,8),(1718000499904,1099520547840,9),(3367850881059,59248673,9)]) (by decide +kernel) (bc (vbP 0x40734830b5939e59e6 q75) (bc (vbP 0x4073482cb30c4519df920a649e5 q2) (bc (vbP 0x1811c22c41c72c84cd54e4924d355491f9a0a64 q2) (bc (vbP 0x30740844c44da13594917a58a5991da1ea65a69 q14) (bc (vbP 0x1c760ba4ca54757a18a59a5a9de q27) (bc (vbP 0x1c12822c648848ba4c59391891aa5da1ea69 q27) (bc (vbP 0x34738830c4cd50e50f49251391f960a64 q2) (bc (vbP 0x48860ba4c5d4757a18a1aa1d91ea65a69 q27) (bc (vbP 0x1811c22c534740830c4cd58e4514925d791f9e0a64 q1) (bc (voP q158) (bc (voP q159) vc))))))))))))
lemma q162_b:V 25776096795 8589935633 [25,1538,6291456,8592032264,17184064528] 7:=vaP 0xffffff 0 0 [] vc
lemma q162:V 231934527000 77309412368 [6291456,8592032264,17184064528,68719476760,137438955008] 7:=vbP 0x942901 q162_b
lemma q163_b:V 27924103195 10737942545 [27,6815744,2148007938,8592031752,17184063504] 6:=vaP 0x1ffffff 0 0 [] vc
lemma q163:V 96643579930 79457419280 [6815744,2148007938,8592031752,17184063504,68719476762] 6:=vbP 0x901 q163_b
def q161_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (60,3,[24,48])) (.leaf (108,3,[12,72]))) (.branch 93 (.leaf (1900,5,[72,524,1056,1792])) (.leaf (1572,3,[1056,1536])))) (.branch 186 (.branch 155 (.leaf (4720001,3,[1408,4195328])) (.leaf (51,3,[18,48]))) (.branch 217 (.leaf (6815871,5,[79,90,524291,2097164])) (.leaf (451,3,[66,131,450])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q161_o:vz 6817791 525397 q161_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q161_b:V 6817791 525397 [90,1920,524419,2097676,4195376,6815744] 9:=vdP 0xffffffffffff 133152 141473 [(6293372,8),(1523,7),(6815871,7)] (vj (van q161_t) q161_o) (bc (vbP 0x843886907949 q162) (bc (vbP 0xc1242244906947b48b89b4a965ba6 q137) (bc (vbP 0x7c1843886907 q163) vc)))
lemma q161:V 234082535066 79457420304 [6815744,2148008066,8592032264,17184064528,68719476762,137438955136] 9:=vbP 0x9499078868437c1 q161_b
lemma q165_b:V 45108166703 10746331168 [43,11010048,2148007938,8592031752,34368127008] 7:=vaP 0x3fffffff 0 0 [] vc
lemma q165:V 2312850898986 10746331168 [11010048,2148007938,8592031752,34368127008,68719476778] 7:=vbP 0xa43901 q165_b
def q164_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (60,3,[40,48])) (.leaf (671089148,5,[104,134217836,536870960,671088768]))) (.branch 93 (.leaf (570425843,5,[98,33554531,536870960,570425472])) (.branch 124 (.leaf (371,4,[48,51,98])) (.leaf (2621775,4,[524291,2097164,2621440,2621514]))))) (.branch 248 (.branch 186 (.leaf (681574804,5,[10485760,136314884,136315268,671088768])) (.branch 217 (.leaf (2621775,4,[524363,2097164,2621440,2621514])) (.leaf (2621775,4,[74,524291,2621452,2621514])))) (.branch 279 (.leaf (671089148,4,[134217836,536870960,536871032,671088768])) (.branch 310 (.leaf (681574804,5,[10485760,144703492,545259536,671088768])) (.leaf (536871136,3,[96,536870944]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q164_o:vz 715653631 176685221 q164_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q164_b:V 715653631 176685221 [106,11010048,34078723,136314892,545259568,704643200] 9:=vdP 0xffffffffffffff 8521760 9320673 [(11010431,8),(671089148,6),(570425843,6),(681574804,6)] (vj (van q164_t) q164_o) (bc (vbP 0x7c18438c5907a49 q165) (bc (vbP 0x2832c43054062c74484896cc40d7526d36d7758 q61) (bc (vbP 0x2812c23054062c744848964c40d752653657758 q61) (bc (vbP 0x6c15426c55484897535d46d55d66d891ca5e q135) vc))))
lemma q164:V 3413067169834 1110425731104 [11010048,2181562370,8726249480,34904997920,68719476778,1100216270848] 9:=vbP 0xa49a089078c58437c1 q164_b
lemma q168_b:V 27263078527 9009369105 [27,102404,419430432,1090523137,8724185096,17448370192] 8:=vaP 0x7fffffffffffffff 0 0 [] vc
lemma q168:V 3669395345433 9009369105 [1090523137,8724185096,17448370192,68719476761,274878009344,1099931058176] 8:=vbP 0xa47a06983902 q168_b
def q167_t:vaa:=(.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (285285954,3,[70144,16781314,268501056,285213696])) (.leaf (805504816,3,[304,268501008,537002016,805307392]))) (.branch 93 (.leaf (15,3,[9,12])) (.leaf (805504816,3,[304,268501008,805438496])))) (.branch 186 (.branch 155 (.leaf (201521,3,[305,69649,135201])) (.leaf (285285954,3,[16781314,268505664,285213696,285281346]))) (.branch 217 (.leaf (151035398,4,[2054,37376,16781314,134250500,150995968])) (.branch 248 (.leaf (151035398,4,[37376,16781314,134255108,150995968])) (.leaf (805504816,4,[304,197424,268501008,537002016])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (419536735,6,[16781315,134250781,268501072,419431424,419534617])) (.leaf (402755420,4,[99096,134250780,268501072,402654208]))) (.branch 372 (.leaf (402753304,3,[134250776,268501008,402654208,402753024])) (.leaf (2399,5,[15,92,281])))) (.branch 465 (.branch 434 (.leaf (419536735,6,[16781315,134250781,268501072,268538713,419431424])) (.leaf (956538566,6,[16781314,134250500,268501056,956433536,956536448]))) (.branch 496 (.leaf (36870,3,[4098,36864])) (.branch 527 (.leaf (136099,3,[289,4099,135840])) (.leaf (70483,3,[273,4099,70224]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (138147,3,[289,2050,4099,135840])) (.leaf (105311,6,[281,32780,36879,102992]))) (.branch 651 (.leaf (105030,5,[69698,98372,102912])) (.leaf (2556,5,[92,172,312])))) (.branch 744 (.branch 713 (.leaf (285318722,3,[16781314,268501056,268538432,285213696])) (.leaf (419536454,6,[16781314,134250500,268501056,419431424,419433542]))) (.branch 775 (.leaf (170927,5,[297,4099,32780,168608,168873])) (.branch 806 (.leaf (687869359,5,[297,2319,16777219,134217740])) (.leaf (956403678,5,[99096,16777498,134250508,268501072,956302336])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (105311,6,[281,36879,69715,102912])) (.leaf (105311,6,[281,4099,36879,102992]))) (.branch 930 (.leaf (170927,5,[297,4099,32780,168480,168745])) (.leaf (105311,6,[281,4099,98396,102992])))) (.branch 1023 (.branch 992 (.leaf (688037807,6,[168745,16781315,134250508,537002144,687867177])) (.leaf (92,3,[12,24]))) (.branch 1054 (.leaf (170927,6,[297,4099,32780,168608])) (.branch 1085 (.leaf (134324063,6,[281,4099,69715,102912,134250508])) (.leaf (687869359,6,[297,16777219,536871072,553651619,687866880]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q167_o:vz 956538879 419434549 q167_t=true:=by decide +kernel
def q167_k:Nat→List W→Nat:=va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x52001b5e20067d7c0014dd78000005c52053f5e00066d7c0014dd780019b5f000336bee4063f7948006d780029baf32033c8c4406790800004fe00019a46000336be00086e8c00089a9800213a30001200ce40e7b18c80cfaf8000095f30030e3060063d70c80cfafb003073012013c0c240278188808f210003133160060e600000003d801839811011e42 0x2520000046400000948000000c00052652000004640000094800001190000023200060c600000094800001290200200404004008000002e000110420000023200000484000008880000121000020040400400808008018000000f1001023000060c6008008018000013000012400000020180800801000001310000026000000024000009800011200 0x20000060000400c000080180000018020020060000400c0000801800010030001201e04000468000048780001003100100084004010000000560001804400010018000020080000801800010030001200020020010400408e8000005c2002002020020470400408e8003033002002004000248008008920000110112002002000000030800800801001002 0x400001400004414c000400600000000100100180006017000040060000900f000220a62002003008000018000800c2002008040064900000009c000192000001201e0000400c0008928000212a00000000040040100800802800000119300008004004014080080281001001010012408040040088800200000210216004084000000001001001010010040 0x42001b4600064800001495000000000400401400006494000149100001925000032400400401404000006000292a03200080044001000000000000000000000324a000084a8000000000000000000000000e4081200800c9ac8000000030030c0060001000c8002002002002012000800200200108808621000000000000000000000001800020011000400 0x520008002002003000000000000000052000a520000000000149948000000000000000e40010000000000000293a93200188c00000000000000000000000000000000000000000000000000000000000000e40e5a00c800200000000000000000000000000c80cb8c8000000000000000240010000000000000000000000000000000000000000000000000 0xc000000180000003000000030000000c000000180000002800000060000000c000000140000002800000050000000c0000000c0000002800000050000000c0000000c000000180000003000000060000001800000030000000500000006000000100000003000000040000000800000010000000180000003000000060000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q167_b:V 956538879 419434549 [313,233984,16781315,134250508,268501072,537002144,956302336] 10:=vdP 0xffffffffffffffffffffffff 545392672 596523233 [(419536735,9),(170927,7),(687869359,7),(939527676,7),(419536454,7)] (vj q167_k q167_o) (bc (vbP 0x78284388790998aa0ba4c q168) (bc (vbP 0x10240314578684888990a98c451a52a62a63a65a67 q102) (bc (vbP 0x3814024435045865c840960b38c6116125d575775869971c q123) (bc (vbP 0x3834044455065875c858970b44c44f7115925d575775b75c75d q123) (bc (vbP 0x3c26c66c74086c940a6cb70c34d40e70f7104516d26d47156186d971c q122) vc)))))
lemma q167:V 3704292085817 9009369137 [1090523137,8724185096,17448370192,34896740384,68719476793,274878140416,1100467929088] 10:=vbP 0xa4ca0b98a9098c8887843782 q167_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q166_b:V 62159831039 9009372209 [59,3652,233600,956301568,1090523201,8724185608,17448371216,34896742432] 11:=vaP 0x3fffffffffffffffffffffffffffffffffffff 32 32 [(62159827387,11)] (bc (vbP 0x902988a09a4e q167) vc)
lemma q166:V 3841731042937 9009372209 [1090523201,8724185608,17448371216,34896742432,68719476793,137438957120,274878140416,1100467929088] 11:=vbP 0xa4ea09988943902 q166_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=vao 4063 6 [68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2288143828179,2269890216977,8),(432718034112,414464349184,8),(2423435297873,2199023256593,7),(2614561353920,139586441216,7),(2630667543680,277025391616,7),(2547989368837,2199023259653,7),(234082535066,79457420304,9),(2829312589835,560493756417,8),(3413067169834,1110425731104,9),(3841731042937,9009372209,11)]) (by decide +kernel) (bc (vbP 0xc11c47c54c754858b55479785f965 q76) (bc (vbP 0x1c73487cb7cd40e8918937d479789f9659a6 q75) (bc (vbP 0x30140544748b451792913957a5879991d89e95fa63965 q14) (bc (vbP 0x3477cc79299f960a64 q2) (bc (vbP 0x1c734834b7cc34d40e7d189295f9a09a3a649a6 q2) (bc (vbP 0x40144344d48f491812913997a5891981d79e99fa61a67 q14) (bc (voP q161) (bc (vbP 0x1811c22c42c754884c84d48e7925538567d891f9e0a64 q1) (bc (voP q164) (bc (voP q166) vc)))))))))))
lemma q170_b:V 587204847 50333741 [35,2244,16777281,33554562,536872992] 7:=vaP 0xfffffff 0 0 [] vc
lemma q170:V 2337049413859 2336512542753 [35,16777281,33554562,536872992,137438955712] 7:=vbP 0xa44943 q170_b
lemma q171_b:V 579338303 42467385 [35,8912900,34078722,545259552,570425352] 7:=vaP 0x1fffff 0 0 [] vc
lemma q171:V 283193542967330 282643250282528 [34078722,545259552,68719476770,549764726784,1100082053120] 7:=vbP 0xc05a049c3901 q171_b
lemma q172_b:V 553650279 16779303 [33,2114,16777281,536872992] 5:=vaP 0xfff 0 0 [] vc
lemma q172:V 2337015859297 2336478988321 [33,16777281,536872992,137438955584] 5:=vbP 0xa43942 q172_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q169_b:V 596379887 59246637 [35,2244,9175040,17039425,34078850,545261600] 9:=vaP 0x1fffffffffff 545392672 596514913 [(596379852,8),(587204847,8),(596377643,8),(579340428,6),(553650285,6)] (bc (vbP 0x4c14824c34845c61c75d3954a58659 q170) (bc (vbP 0x943a44 q170) (bc (vbP 0x9019c44c6a13c1991aa1ea28c29 q171) (bc (vbP 0x4c14c31445c61c7614958659a5aa66 q172) (bc (vbP 0x943a44 q172) vc)))))
lemma q169:V 2337058588899 2336521455649 [35,9175040,17039425,34078850,545261600,137438955712] 9:=vbP 0xa44943 q169_b
lemma q174:V 596377600 59244544 [17039360,34078720,587202560] 4:=vaP 0xff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q173:V 988282938 445120560 [58,15204352,34078722,272629776,545259552] 8:=vaP 0x7ffffffff 8521760 9320545 [(954204216,7),(715653162,7),(939524152,5),(715653120,5)] (bc (vbP 0x3043454465cd58e5527537147567176d875971a75c q24) (bc (vbP 0x30234444644d44e7536547566d86d9 q24) (bc (vbP 0x4844c55c67537146d86d971a q174) (bc (vbP 0x7536547566d86d9 q174) vc))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q175:V 732868608 193466368 [176128,11272192,17043456,34086912,136347648] 8:=vaP 0xfffffffff 133152 145633 [(698781696,7),(715653120,5),(596377600,5)] (bc (vbP 0x48430560648d4906125936d885989c8de8a2 q18) (bc (vbP 0x4c36465496cc6566586da6db q62) (bc (vbP 0x4c364648960c4d365465869a q62) vc)))
lemma q177_b:V 596379843 59246592 [2240,9175041,17039424,34078848,545261568] 7:=vaP 0x3fffffff 0 0 [] vc
lemma q177:V 2749375449280 59246592 [2240,17039424,34078848,545261568,549764988928] 7:=vbP 0xa429c1 q177_b
lemma q178_b:V 596377647 59244577 [35,9175044,17039361,34078722,545259552] 7:=vaP 0x3fffffff 0 0 [] vc
lemma q178:V 2749375447075 59244577 [35,17039361,34078722,545259552,549764988928] 7:=vbP 0xa449c3 q178_b
def q179_t:vaa:=(.branch 31 (.leaf (2578,3,[514,2560])) (.leaf (122,3,[10,40])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q179_o:vz 2943 2087 q179_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q179_b:V 2943 2087 [44,261,522,2096,2816] 7:=vdP 0x1ffffff 0 0 [] (vj (van q179_t) q179_o) vc
lemma q179:V 474989023202092 52776558135332 [44,2816,17592186044676,35184372089352,140737488357408] 7:=vbP 0xc07bc5b42b01 q179_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q176_b:V 596379887 59246625 [35,2240,9175044,17039425,34078850,545261600] 9:=vaP 0x1ffffffffffff 133152 137313 [(596379852,8),(596377647,8),(587204843,8)] (bc (vbP 0x9c3a44 q177) (bc (vbP 0x9c3a44 q178) (bc (vbP 0x81202204247b08249b0ab59bdac1eb6dbeec30 q179) vc)))
lemma q176:V 2749375449315 59246625 [35,2240,17039425,34078850,545261600,549764988928] 9:=vbP 0xa449c3 q176_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079:root 4079:=vao 4079 6 [68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2336781055168,137757725696,8),(2337058588899,2336521455649,9),(2887035915264,2749055896576,7),(3471960967232,1099528407040,7),(2818077884450,2267785199648,7),(2818094923811,2199082500129,8),(2886541771968,550075106304,8),(2749375449315,59246625,9)]) (by decide +kernel) (bc (vbP 0x4c75885cb74d7ce8916146177588d971a75d89e8a08e39e6 q145) (bc (voP q169) (bc (vbP 0x74870ba4c5d49d8a5a95e q27) (bc (vbP 0x78860c60d8ce75279979e95fa20a64a66a69 q2) (bc (vbP 0x1c228674864ba4c65475791891a91d9dea65 q27) (bc (vbP 0xc19049059139d69179d9a5c9dda68 q173) (bc (vbP 0x3073483cb3cd9525935969579d871971c95da5e9e6 q175) (bc (voP q176) vc)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087:root 4087:=vao 4087 6 [68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2267747714259,2267743257617,8),(2268339253283,59248673,9),(2405186143313,2199023256593,7),(2542629691426,343606296608,7),(2542621970437,2199023259653,7),(2542629425185,2473909555233,7),(2611340914880,137439481856,7),(3608855056384,1099520020480,7),(3412362526762,79465807904,8)]) (by decide +kernel) (bc (vbP 0xc11c44c55477c884b8937d4897965 q76) (bc (vbP 0x64174260634744830c34d44e7536146589e5 q176) (bc (vbP 0x3014054475cb451492913957a58919a5d95ea66 q14) (bc (vbP 0x3444c65529209a2a64 q5) (bc (vbP 0x40144344d58f5915129135d5997a58999a5d91e9a5a67 q14) (bc (vbP 0x1c12864885cba4ca4d4d2593a54a57998a5a99d91ea65 q27) (bc (vbP 0x3474cc4924d399f960a649a6 q2) (bc (vbP 0x4478c85cc78e4928d899fa20a64a67a69 q2) (bc (vbP 0x1c224428690b90ca57a23a69 q60) vc))))))))))
lemma q181:V 50478379008 10746335232 [12320768,1074008064,2148016128,8592064512,34368258048,50465865728] 8:=vaP 0x3ffffffffffff 0 0 [] vc
lemma q182:V 41886316992 2156402688 [2496,10223616,1074008128,2148016256,34368260096,41875931136] 8:=vaP 0x7fffffffffffff 0 0 [] vc
def q180_t:vaa:=(.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (798720,3,[532480,786432])) (.leaf (8915386,3,[524418,8390922,8912928,8915120]))) (.branch 93 (.leaf (38741,4,[261,4161,33364])) (.branch 124 (.leaf (2655158,3,[262,524418,2621472,2654900])) (.leaf (13779,4,[259,4161,8402]))))) (.branch 248 (.branch 186 (.leaf (8787241,4,[266241,8519945,8650784])) (.branch 217 (.leaf (144651,5,[267,135177,139274])) (.leaf (2655158,3,[262,524418,2654756,2654900])))) (.branch 279 (.leaf (2655158,3,[262,524418,2130580,2621472])) (.branch 310 (.leaf (137545,3,[2112,133385])) (.leaf (2630582,3,[262,533138,2097668,2621472])))))) (.branch 527 (.branch 434 (.branch 372 (.leaf (4421,3,[68,261])) (.branch 403 (.leaf (9319456,5,[798720,8785920,9175072])) (.leaf (11013054,4,[270,524418,2097668,8390656,11010080])))) (.branch 465 (.leaf (9321712,5,[266304,534736,8521728,9175072,9185520])) (.branch 496 (.leaf (36869,3,[5,4097])) (.leaf (12291,3,[3,4097]))))) (.branch 620 (.branch 558 (.leaf (9319722,5,[266240,532482,8519946,9175072])) (.branch 589 (.leaf (138585,4,[2128,4161,133385])) (.leaf (144651,5,[267,4097,131080,139274])))) (.branch 651 (.leaf (46343,5,[263,12291,36869])) (.branch 682 (.leaf (146640,5,[2256,12480,141440])) (.leaf (2930416,5,[2396880,2663120,2883616])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q180_o:vz 11452415 8919046 q180_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q180_b:V 11452415 8919046 [271,2768,266305,532610,2130436,8521736,11272224] 10:=vdP 0xfffffffffffffffffffff 8521760 9320545 [(11449647,9),(9321979,9),(9321712,7),(171869,7)] (vj (van q180_t) q180_o) (bc (vbP 0x3815027837c48068498cb8cf8158df8208618e2 q181) (bc (vbP 0x3815027847c58067c98cb8cf8158df820 q182) (bc (vbP 0x5c14844c55c64873c840b78c78d84e490491892913994a5889f8a2a65 q102) (bc (vbP 0x3814835045455c778980a84b8cc84f5d35558168d885f8618e2 q39) vc))))
lemma q180:V 3757034093248 10746337280 [1074008128,2148016256,8592065024,34368260096,137438956224,274889179136,1145682526208] 10:=vbP 0xa4ba099869458c48437c2781 q180_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091:root 4091:=vao 4091 6 [68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(412321920192,412317389824,8),(2279556821003,79457423361,9),(2405181768980,2199023256596,7),(2542630756390,2267751645220,8),(2405181756497,2336462214161,7),(2611340914880,137439481856,7),(2611344643136,274877912064,7),(2473910483136,2473910081536,8),(3454227518528,1099511632896,7),(3757034093248,10746337280,10)]) (by decide +kernel) (bc (vbP 0x48830b58e9659a6 q75) (bc (vbP 0x78230348450e810854815 q133) (bc (vbP 0x30344548958b5cf4915d2913957a58a5995d91ea65 q14) (bc (vbP 0x3024836064cd4ce64f4d2993914755a58a59a5a91e91f9a0a64 q143) (bc (vbP 0x1c12c54c740830ba4c58d5d1594958a5a95d91ea65 q27) (bc (vbP 0x48748830c4cd48e4924d399f960a649a6 q2) (bc (vbP 0x48848b30c48d58e49149259395f9a0a64 q2) (bc (vbP 0x48218430548748830c54d58e7d28538568988a09a6 q76) (bc (vbP 0x78878b30c78d88e79179295fa20a64 q2) (bc (voP q180) vc)))))))))))
def q183_t:vaa:=(.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (579477507,3,[8912897,34086912,545390592,570425346])) (.leaf (579477507,3,[8912897,34086912,578945026]))) (.branch 93 (.leaf (306782211,3,[34086912,273219585,301989890])) (.leaf (9054337,4,[532608,8521728,8912897,9052161])))) (.branch 186 (.branch 155 (.leaf (579479683,5,[8912897,34087040,545392640,570425346,579477635])) (.leaf (302064770,4,[33562752,268502016,301989890,302063618]))) (.branch 217 (.leaf (9054337,3,[534656,8521728,8912897])) (.branch 248 (.leaf (302064770,4,[268502016,268502018,301989890,302063618])) (.leaf (302064770,3,[1152,33562752,268502016,301989890])))))) (.branch 434 (.branch 341 (.branch 310 (.leaf (526465,3,[524289,524416])) (.leaf (12782721,3,[3200,4260864,8521728,12582913]))) (.branch 372 (.leaf (579340419,4,[8912897,545259523,545261568,570425346])) (.branch 403 (.leaf (306708611,3,[34078848,273154049,301989890])) (.leaf (12790913,4,[204800,8521728,12582913,12649473]))))) (.branch 496 (.branch 465 (.leaf (4719744,3,[524416,4718592])) (.leaf (4719744,3,[4195328,4718592]))) (.branch 527 (.leaf (306783363,5,[4718593,34152576,272696320,301989890])) (.branch 558 (.leaf (579479683,5,[8912897,34218112,545392640,570425346])) (.leaf (570427522,3,[128,33554560,570425346])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q183_o:vz 852176003 310905856 q183_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q183_b:V 852176003 310905856 [204800,13107201,34087040,272696320,545392640,838860802] 9:=vdP 0xffffffffffff 32 33 [(851971203,8)] (vj (van q183_t) q183_o) (bc (vbP 0x9819c2 q33) vc)
lemma q183:V 825485896832 310905856 [204800,34087040,272696320,545392640,274891014144,550594674688] 9:=vbP 0x9c2981 q183_b
lemma q185_b:V 37086562435 2189953025 [8912896,570425345,2181562496,34904999936,36507222018] 7:=vaP 0xffffff 0 0 [] vc
lemma q185:V 1686354004096 551945766912 [8912896,2181562496,34904999936,550326239232,1136018849792] 7:=vbP 0xa029c1 q185_b
lemma q186_b:V 45108169345 10746333184 [11010048,2148008064,8592032256,34368129024,45097156609] 6:=vaP 0x1ffffff 0 0 [] vc
lemma q186:V 1144619797120 10746333184 [11010048,2148008064,8592032256,34368129024,1144608784384] 6:=vbP 0xa01 q186_b
def q184_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (2578,3,[18,514])) (.leaf (570427520,3,[536872960,570425344]))) (.branch 93 (.leaf (671091200,3,[536872960,671088640])) (.branch 124 (.leaf (570427549,5,[21,2068,536872964,570425352])) (.leaf (2622099,3,[19,524417,2621954]))))) (.branch 217 (.branch 186 (.leaf (681574920,3,[545259520,671088648])) (.leaf (2711,5,[23,2181,2566]))) (.branch 248 (.leaf (570427545,5,[17,33554561,536872960,570425352])) (.branch 279 (.leaf (570427549,5,[33554561,33554585,570425352,570425373])) (.leaf (570427549,5,[21,33554585,570425352,570425481]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q184_o:vz 715655839 176687115 q184_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q184_b:V 715655839 176687115 [23,11010048,34078849,136315394,545261572,704643080] 9:=vdP 0xffffffffffff 133152 141473 [(579340445,8),(671091230,7),(11012759,7)] (vj (van q184_t) q184_o) (bc (vbP 0x7c18c39c4a05 q185) (bc (vbP 0x2829037446c590a94cb5cb9eba5b66 q137) (bc (vbP 0x7c18428c3a05 q186) vc)))
lemma q184:V 1695080254080 560669919232 [11010048,2181562496,8726249984,34904999936,550460456960,1144608784384] 9:=vbP 0xa059c48c38427c1 q184_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093:root 4093:=vao 4093 6 [68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2749366417600,2748829407232,8),(825485896832,310905856,9),(2611344643136,274877912064,7),(2611352898560,412325252096,7),(2611344909440,137439478784,7),(2886268367040,2199073591296,7),(2886503306304,2336747426816,7),(3454227518528,1099511632896,7),(1695080254080,560669919232,9)]) (by decide +kernel) (bc (vbP 0x7424442c57474484cd54e5926547d985a89e9e6 q76) (bc (voP q183) (bc (vbP 0x40758858b58c48e59159295f9a0a64 q2) (bc (vbP 0x44240494644b40c9514d25d45969989609a2a64 q5) (bc (vbP 0x58740858b58c4cd59159299f960a649a6 q2) (bc (vbP 0x40744848e491952957a5895a95d9dea66a68 q14) (bc (vbP 0x1c7a4ca4d4d1a54a57958a59a5a9dea68 q27) (bc (vbP 0x40788888b88c78e89189295fa20963a64 q2) (bc (voP q184) vc))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=vao 4094 6 [68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2473911013413,274886299685,8),(3310348926987,3309272825857,8),(2512078503971,2206728225,9),(1394795611347,277025915921,9),(3023827369994,2199191552000,7),(3024236314658,2748821536800,7)]) (by decide +kernel) (bc (vbP 0x4c158364670d74f7d28938d58977187de8a08e39e7 q145) (bc (vbP 0x10178248459385489fa26 q76) (bc (vbP 0x6017426467878c87cc5d48e09e7 q176) (bc (vbP 0xc15824844c524788878a7cb5537d479689785f9a5a26 q161) (bc (vbP 0x3024044cd5519924d3994996997a5865999aa5ca5d9dea68 q14) (bc (vbP 0x1c2286a4c6547579d89dd99ea67a68 q27) vc)))))))
lemma q187_b:V 223 13 [3,65,138,196] 6:=vaP 0xfff 0 0 [] vc
lemma q187:V 290408508686531 8933531975681 [3,65,137438953664,8796093022338] 6:=vbP 0xc05ac4943 q187_b
lemma q188_b:V 1119 1049 [19,65,1044,1088] 6:=vaP 0xfff 0 0 [] vc
lemma q188:V 351912440366161 281474976711697 [65,1088,68719476753,70368744178704] 6:=vbP 0xc04b83902 q188_b
lemma q190_b:V 20815 4109 [7,328,4161,16644,20480] 6:=vaP 0xffff 0 0 [] vc
lemma q190:V 206158451013 137438957573 [4161,16644,20480,68719476741,137438953792] 6:=vbP 0x944902 q190_b
lemma q191_b:V 2159 2093 [35,65,2088,2116] 4:=vaP 0x3ff 0 0 [] vc
lemma q191:V 140943646787681 140874927310881 [65,68719476769,137438955584,140737488357408] 4:=vbP 0xbc4943902 q191_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q189_b:V 153983 6205 [39,2376,4161,16644,133168,151552] 8:=vaP 0x7ffffffff 133152 145633 [(20815,7),(2366,5),(2171,5)] (bc (vbP 0x902944 q190) (bc (vbP 0x81082183904945207bc9be5be6 q191) (bc (vbP 0x902944bc5 q191) vc)))
lemma q189:V 140943646939493 140874927314981 [4161,16644,151552,68719476773,137438955840,140737488488480] 8:=vbP 0xbc5944902 q189_b
lemma q193:V 44023417449 8589936673 [41,2624,1073741889,8589935112,34359740448] 6:=vaP 0xfffff 0 0 [] vc
lemma q194:V 9663677001 8589934593 [9,576,1073741889,8589935112] 4:=vaP 0xff 0 0 [] vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q192:V 44023585385 8589940769 [41,2624,167936,1073745985,8589967880,34359871520] 8:=vaP 0x7ffffffff 8521760 9320545 [(44023582761,7),(44023417449,7),(42949839360,5),(9663713856,5)] (bc (vbP 0x1414473ca30c44d8df q193) (bc (voP q193) (bc (vbP 0x2c12444473ca8df q194) (bc (vbP 0x3013c4 q194) vc))))
def q195_t:vaa:=(.branch 31 (.leaf (262151,3,[262145,262148])) (.leaf (4194326,3,[18,4194320])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q195_o:vz 12848255 8391733 q195_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q195_b:V 12848255 8391733 [51,3136,262209,4195344,8390696,12845060] 8:=vdP 0x7ffffffff 0 0 [] (vj (van q195_t) q195_o) vc
lemma q195:V 141355976494193 549764205617 [3136,262209,4195344,68719476785,549768658944,140737496746016] 8:=vbP 0xbc49c3902 q195_b
lemma q197_b:V 12779583 8388670 [49,196608,4259858,8519716,12582912] 6:=vaP 0xffffff 0 0 [] vc
lemma q197:V 492649941499952 492581217632304 [196608,12582912,68719476784,70368748437520,140737496875040] 6:=vbP 0xc04bc3b82901 q197_b
lemma q198_b:V 8785967 8392749 [35,135168,266241,8519716,8650752] 6:=vaP 0x3ffff 0 0 [] vc
lemma q198:V 422281193328673 422212473458721 [135168,266241,8650752,68719476769,140737496875040] 6:=vbP 0xc04bc3902 q198_b
lemma q199_b:V 4526111 4125 [19,69632,266241,4259860,4456448] 6:=vaP 0xfffff 0 0 [] vc
lemma q199:V 351912444891153 351843720892433 [69632,266241,4456448,68719476753,70368748437520] 6:=vbP 0xc04b83902 q199_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q196_b:V 13045887 8392829 [51,200704,266241,4259860,8519720,12845056] 8:=vaP 0xffffffffff 133152 137313 [(12779646,7),(8786027,7),(4526167,7)] (bc (vbP 0x902b83bc4c07 q197) (bc (vbP 0x902bc4c07 q198) (bc (vbP 0x902b83c07 q199) vc)))
lemma q196:V 492649941766193 492581217636401 [200704,266241,12845056,68719476785,70368748437520,140737496875040] 8:=vbP 0xc07bc4b83902 q196_b
def q200_t:vaa:=(.branch 62 (.branch 31 (.leaf (786447,4,[262145,524290,786440])) (.leaf (524414,4,[38,48,524290,524296]))) (.branch 93 (.leaf (8650840,3,[262144,8388624,8650760])) (.branch 124 (.leaf (118,3,[2,38,48])) (.leaf (8650877,5,[262181,8388656,8650760])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q200_o:vz 9175167 8913005 q200_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q200_b:V 9175167 8913005 [39,262145,524290,8388656,9175048] 7:=vdP 0x1fffff 0 0 [] (vj (van q200_t) q200_o) vc
lemma q200:V 422830949531683 282093460914209 [262145,524290,68719476771,549764988928,140737496743968] 7:=vbP 0xc07bc59c4903 q200_b
lemma q202_b:V 9052207 8912929 [34,139265,532490,8519712,8912900] 6:=vaP 0xfffff 0 0 [] vc
lemma q202:V 9620735795234 274886819872 [34,8519712,274878046208,549764726784,8796093554690] 6:=vbP 0xac49c3981 q202_b
lemma q203_b:V 9584687 8388645 [36,147457,1064972,8519712,9437186] 5:=vaP 0xfffff 0 0 [] vc
lemma q203:V 18416829349924 274886295588 [36,8519712,274878054400,549765251072,17592187109380] 5:=vbP 0xb049c2981 q203_b
lemma q204_b:V 1597455 524289 [24577,532484,1064968,1572866] 4:=vaP 0xfff 0 0 [] vc
lemma q204:V 27212914384896 274878431232 [274877931520,549757386752,8796093554688,17592187109376] 4:=vbP 0xb04ac39c2981 q204_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q201_b:V 10117247 8912933 [38,155649,532498,1065028,8519712,9961480] 8:=vaP 0xffffffffff 133152 145569 [(9052219,7),(9584749,6),(1597529,5)] (bc (vbP 0x9819c4ac5 q202) (bc (vbP 0x9819c4b07 q203) (bc (vbP 0x9819c4ac5b07 q204) vc)))
lemma q201:V 27212922904614 274886819876 [38,8519712,274878062592,549765775360,8796093554690,17592187109380] 8:=vbP 0xb07ac59c4981 q201_b
lemma q206_b:V 79055 5124 [1217,4160,8324,66560,77826] 6:=vaP 0x1fffff 0 0 [] vc
lemma q206:V 290683386672320 8796093027328 [4160,66560,137438954688,274877984768,8796093030528] 6:=vbP 0xc04ac3982941 q206_b
lemma q207_b:V 223 9 [3,65,138,196] 4:=vaP 0x3ff 0 0 [] vc
lemma q207:V 290408508686531 8796093022209 [3,65,137438953664,8796093022338] 4:=vbP 0xc05ac4943 q207_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q205_b:V 79359 5169 [19,1220,4161,8354,66576,77832] 8:=vaP 0xffffffffff 133152 145633 [(79340,7),(74042,5),(487,5)] (bc (vbP 0x943984ac6c09 q206) (bc (vbP 0x1011041851c6407348949acec11c26 q207) (bc (vbP 0x943ac6c09 q207) vc)))
lemma q205:V 290683386672339 8796093027345 [19,4161,66576,137438954688,274877984768,8796093030530] 8:=vbP 0xc09ac6984943 q205_b
lemma q208_b:V 596520991 59248660 [143361,9175042,17043460,34086920,545390608,587202560] 8:=vaP 0x1ffffffffffff 0 0 [] vc
lemma q208:V 154756858130432 145135594115072 [587202560,274878050304,549764988928,4398063554560,8796127109120,140738033745920] 8:=vbP 0xbc5ac4a839c2981 q208_b
lemma q209_b:V 872418575 335547402 [3329,67109122,268436484,536872968,872415232] 7:=vaP 0xffffff 0 0 [] vc
lemma q209:V 228836729949440 158330009947136 [872415232,137438956800,17592253153536,70369012614144,140738025228288] 7:=vbP 0xbc4b83b02941 q209_b
def q210_t:vaa:=(.branch 31 (.leaf (266608,4,[4112,262176,266304])) (.branch 62 (.leaf (2621870,4,[14,524290,2097288,2621472])) (.leaf (2396656,5,[266304,299088,2130048,2359328]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q210_o:vz 2929151 528869 q210_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q210_b:V 2929151 528869 [15,45072,266305,532482,2130056,2883616] 8:=vdP 0xffffffffffffff 0 0 [] (vj (van q210_t) q210_o) vc
lemma q210:V 321950751436811 321675871129601 [532482,68719476747,274877952000,549758697472,4398046777345,35184374218760] 8:=vbP 0xc09b48a879c6985903 q210_b
lemma q211_b:V 1597455 524293 [24577,532482,1064964,1572864] 6:=vaP 0x7fff 0 0 [] vc
lemma q211:V 308138135281664 17867064475648 [1572864,274877931520,8796093554688,17592187109376] 6:=vbP 0xc04b03ac2981 q211_b
lemma q212_b:V 323825695 319295496 [77824,4980736,17043458,34086916,272695304,318767105] 8:=vaP 0xffffffffffff 0 0 [] vc
lemma q212:V 366137695875072 70369063473152 [77824,4980736,1099830394880,4398063554560,8796127109120,70369016872960] 8:=vbP 0xc05b84ac3a82a01 q212_b
lemma q213_b:V 106495 5265 [27,1604,4193,33416,66832,102400] 8:=vaP 0x3ffffffffffff 0 0 [] vc
lemma q213:V 391632298022489 35184372093969 [102400,68719476761,137438955072,4398046515265,35184372122120,70368744244240] 8:=vbP 0xc0cb89b48a86943902 q213_b
lemma q214_b:V 1023 557 [7,81,162,456,772] 7:=vaP 0x1ffffff 0 0 [] vc
lemma q214:V 30923764531655 26525718020101 [7,137438953920,4398046511169,8796093022338,17592186044676] 7:=vbP 0xb0aac6a85944 q214_b
lemma q215_b:V 50331903 50331693 [7,200,16777281,33554594,50331664] 7:=vaP 0xffffff 0 0 [] vc
lemma q215:V 10101813412035 9002301784065 [16777281,68719476739,137438953664,1099561959424,8796126576770] 7:=vbP 0xac6a05944903 q215_b
lemma q217_b:V 2047 1085 [15,65,162,464,772] 6:=vaP 0x3fffffff 0 0 [] vc
lemma q217:V 308069414207943 290477228163077 [65,68719476743,137438953920,8796093022338,17592186044676] 6:=vbP 0xc0bb0aac6945904 q217_b
lemma q218_b:V 6815775 524309 [26,524291,2097160,6815744] 5:=vaP 0xffff 0 0 [] vc
lemma q218:V 2336469024794 2336462733328 [26,2097160,6815744,137439477762] 5:=vbP 0xa43941 q218_b
lemma q219_b:V 12487 4103 [193,4160,8322,12288] 4:=vaP 0xfff 0 0 [] vc
lemma q219:V 290408508698816 290408508690432 [4160,12288,137438953664,8796093030528] 4:=vbP 0xc03ac2941 q219_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q216_b:V 30719 5181 [15,464,4161,8354,17156,28672] 8:=vaP 0x1ffffffffffff 133152 145569 [(2047,7),(26158,6),(13552,5)] (bc (vbP 0x904945ac6b0ac0b q217) (bc (vbP 0x1033441454c654a58b94ea4fa56a57 q218) (bc (vbP 0x945ac6c0b q219) vc)))
lemma q216:V 308069414236615 290477228167173 [4161,28672,68719476743,137438953920,8796093030530,17592186061060] 8:=vbP 0xc0bb0aac6945904 q216_b
lemma q220_b:V 4981967 525319 [1217,262212,524424,4195328,4980738] 7:=vaP 0x1ffffff 0 0 [] vc
lemma q220:V 13881339282624 5085241803776 [4195328,137438954688,549760794624,4398046773312,8796093546624] 7:=vbP 0xac4a839c2941 q220_b
lemma q222_b:V 4981983 525315 [1217,262212,524424,4195328,4980738] 6:=vaP 0xfffffff 0 0 [] vc
lemma q222:V 295356315993280 687195292672 [4195328,137438954688,549760794624,4398046773312,8796093546624] 6:=vbP 0xc05ac4a839c2941 q222_b
lemma q223_b:V 786943 524301 [3,196,262225,524450,786440] 6:=vaP 0xfffffff 0 0 [] vc
lemma q223:V 295356311797955 687195291649 [3,137438953664,549756600320,4398046773313,8796093546626] 6:=vbP 0xc09ac6a859c4943 q223_b
lemma q224_b:V 4719807 525333 [18,1153,524426,4195344,4718596] 5:=vaP 0x1ffffff 0 0 [] vc
lemma q224:V 290958269219986 687195292688 [18,4195344,137438954624,549760532480,8796093546626] 5:=vbP 0xc06ac49c3941 q224_b
lemma q225_b:V 4457599 1047 [17,1090,262217,4195344,4456452] 5:=vaP 0x1ffffff 0 0 [] vc
lemma q225:V 286560222446673 687194768401 [17,4195344,137438954560,549760270336,4398046773313] 5:=vbP 0xc06a849c3942 q225_b
lemma q226_b:V 12495 4100 [193,4160,8324,12290] 4:=vaP 0xfff 0 0 [] vc
lemma q226:V 290683386605760 8796093026304 [4160,137438953664,274877919232,8796093030528] 4:=vbP 0xc04ac3982941 q226_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q221_b:V 4982783 525341 [19,1220,262241,524674,4195344,4980744] 8:=vaP 0xffffffffffff 545392672 596256865 [(4982764,7),(787439,7),(4720542,6),(4458109,6),(999,5)] (bc (vbP 0x9439c4a86ac9c0a q222) (bc (vbP 0x9439c4a86ac9c0a q223) (bc (vbP 0x9439c4ac9c0a q224) (bc (vbP 0x9439c4a86c0a q225) (bc (vbP 0x301342943986347ac9c0aae6 q226) vc)))))
lemma q221:V 295356315993299 687195292689 [19,4195344,137438954688,549760794624,4398046773313,8796093546626] 8:=vbP 0xc0aac9a869c4943 q221_b
lemma q228_b:V 87375 5131 [1345,4160,16642,66564,86016] 7:=vaP 0x1ffffff 0 0 [] vc
lemma q228:V 369573345973568 299204601713664 [4160,86016,137438954816,17592186061056,70368744244224] 7:=vbP 0xc04b83b02941 q228_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q227_b:V 88063 5695 [23,1352,4161,16676,66704,86016] 8:=vaP 0x1fffffffffff 32 32 [(88040,8)] (bc (vbP 0x944b06b88c0a q228) vc)
lemma q227:V 369642065450325 299273321190421 [4161,86016,68719476757,137438954816,17592186061060,70368744244240] 8:=vbP 0xc0ab88b06944902 q227_b
lemma q229_b:V 13312031 8912925 [204801,532482,4259844,8519688,13107200] 7:=vaP 0x3fffffff 0 0 [] vc
lemma q229:V 501652193484800 492856096063488 [13107200,274878111744,8796093554688,70368748437504,140737496875008] 7:=vbP 0xc05bc4b83ac2981 q229_b
lemma q230_b:V 285283407 285217800 [1089,69634,16781376,268502016,285212676] 7:=vaP 0x1ffffff 0 0 [] vc
lemma q230:V 282987090482240 281475261928448 [16781376,268502016,137438954560,274877976576,1099796840448] 7:=vbP 0xc04a03982941 q230_b
lemma q233_b:V 323827711 319295505 [23,77832,4980768,17043585,34087170,272695824,318767168] 7:=vaP 0x7ffffffffffffffffffffff 0 0 [] vc
lemma q233:V 367031049072659 319295505 [68719476755,274877984768,549760794624,1099830394880,4398063554561,8796127109122,70369016872976] 7:=vbP 0xc0bb8aac9a88a079c6984903 q233_b
lemma q234_b:V 835131391 293605425 [51,200708,12845064,17043585,272695568,545391136,822083648] 7:=vaP 0x7ffffffffffffffffffffff 0 0 [] vc
lemma q234:V 498972955709489 293605425 [68719476785,274878107648,549768658944,1100333711360,4398063554561,70369016872976,140738033745952] 7:=vbP 0xc0bbcab89a88a079c4983902 q234_b
def q235_t:vaa:=(.branch 62 (.branch 31 (.leaf (8654053,3,[37,262273,8389664,8650816])) (.leaf (8654053,3,[37,8389664,8650945]))) (.branch 93 (.leaf (8916326,3,[524582,8389664,8912960])) (.leaf (138413,3,[37,4225,132128,136232]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q235_o:vz 13582335 8917041 q235_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q235_b:V 13582335 8917041 [55,208904,266369,532738,4260368,8520736,13369408] 7:=vdP 0xfffffffffffffffffffff 0 0 [] (vj (van q235_t) q235_o) vc
lemma q235:V 506668715552819 8917041 [68719476787,274878115840,549769183232,4398046777345,8796093554690,70368748437520,140737496875040] 7:=vbP 0xc0cbcbb8aac9a889c7984903 q235_b
lemma q236_b:V 869011455 327680049 [55,13369352,17039489,34078978,272630288,545260576,855638080] 7:=vaP 0xffffffffffffffffffffffff 0 0 [] vc
lemma q236:V 507494204702771 327680049 [68719476787,549769183232,1100367265792,4398063550465,8796127100930,70369016807440,140738033614880] 7:=vbP 0xc0cbcbb8aac9a88a079c4903 q236_b
def q237_t:vaa:=(.branch 93 (.branch 31 (.leaf (51118238,3,[17563658,34078736,50331652])) (.branch 62 (.leaf (51118238,3,[786434,17039368,34078736,50331652])) (.leaf (285282477,3,[69633,16781320,268501024,285212676])))) (.branch 124 (.leaf (306708662,3,[34078736,273154082,301989892])) (.branch 155 (.leaf (50344093,3,[16781320,33566737,50331652])) (.leaf (306708662,3,[4718594,34078736,272629792,301989892])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q237_o:vz 869216511 327684096 q237_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q237_b:V 869216511 327684096 [208897,13369346,17043464,34086928,272695328,545390656,855638020] 7:=vdP 0xfffffffffffffffffffff 0 0 [] (vj (van q237_t) q237_o) vc
lemma q237:V 507700363341824 327684096 [274878115840,549769183232,1100367265792,4398063554560,8796127109120,70369016872960,140738033745920] 7:=vbP 0xc08bc7b86ac5a84a039c2981 q237_b
lemma q238_b:V 647653375 109576228 [39,155656,9961488,34087042,68174084,545391136,637534272] 6:=vaP 0xfffffffffffffffffffff 0 0 [] vc
lemma q238:V 450594256609318 109576228 [68719476774,274878062592,549765775360,1100149161984,8796127109122,17592254218244,140738033745952] 6:=vbP 0xc0bbcab09ac8a079c5984901 q238_b
lemma q239_b:V 22900987215 352326656 [1345,86018,352321540,1090523200,4362092800,17448371200] 6:=vaP 0x7fffffffffffff 0 0 [] vc
lemma q239:V 3733752730944 352326656 [1090523200,4362092800,17448371200,137438954816,274877992960,1099863949312] 6:=vbP 0xa44a03982941 q239_b
lemma q240_b:V 5059583 528401 [23,77832,266305,532610,4260112,4980768] 5:=vaP 0xffffffffffff 0 0 [] vc
lemma q240:V 365931218677779 528401 [68719476755,274877984768,549760794624,4398046777345,8796093554690,70368748437520] 5:=vbP 0xc0ab89ac8a879c6984903 q240_b
def q232_t:vaa:=(.branch 62 (.branch 31 (.leaf (302007958,3,[33554966,268436496,301990016])) (.leaf (805326004,3,[52,268436496,805308576]))) (.branch 93 (.leaf (302007958,3,[22,33554946,268436496,301990016])) (.leaf (306726592,3,[34079232,273155136,301990016]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q232_o:vz 869236735 327684145 q232_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q232_b:V 869236735 327684145 [55,208904,13369408,17043713,34087426,272696336,545392672,855638144] 9:=vdP 0xffffffffffffffffffffffffffffffffffff 142971416741920 156305159755873 [(323844063,8),(835149309,8),(13598591,8),(869027831,8),(869236680,8),(852193022,7),(587365295,7),(5076831,6)] (vj (van q232_t) q232_o) (bc (vbP 0x9039849c7a08a89acab8bc0f q233) (bc (vbP 0x9039849c7a08a89b8bbccc0f q234) (bc (vbP 0x9039849c7a89acab8bbccc0f q235) (bc (vbP 0x9039c7a08a89acab8bbccc0f q236) (bc (vbP 0x9849c7a08a89acab8bbccc0f q237) (bc (vbP 0x7427035046856469079889caa0bacc44e40fb115d4595bd7c1d9a5be7be8c29c2d q238) (bc (vbP 0x18128240368470628778834980a64b88c70d94e44f751992659a1a71ba1da5ea5fa21a63a26a67 q239) (bc (vbP 0x9039849c7a89acab8bc0f q240) vc))))))))
lemma q232:V 507769082818611 327684145 [68719476787,274878115840,549769183232,1100367265792,4398063554561,8796127109122,70369016872976,140738033745952] 9:=vbP 0xc0fbccb8bacaa89a089c7984903 q232_b
lemma q243_b:V 53435633791 285216817 [51,200708,822083592,1090523137,17448370192,34896740384] 6:=vaP 0xfffffffffffffff 0 0 [] vc
lemma q243:V 3695567900721 285216817 [1090523137,17448370192,34896740384,68719476785,274878107648,1100333711360] 6:=vbP 0xa47a04983902 q243_b
lemma q244_b:V 872423423 335547444 [53,3330,67109188,268436624,536873504,872415240] 6:=vaP 0x7fffffffffffffff 0 0 [] vc
lemma q244:V 511479937764660 335547444 [68719476788,137438956800,1100384043008,17592253153540,70369012614160,140738025228320] 6:=vbP 0xc0dbcab88b07a04942901 q244_b
lemma q245_b:V 45108341391 10746333184 [2689,11010050,2148016256,8592065024,34368260096,45097156612] 6:=vaP 0x7fffffffffffff 0 0 [] vc
lemma q245:V 3755960085120 10746333184 [2148016256,8592065024,34368260096,137438956160,274888916992,1144608784384] 6:=vbP 0xa44a03982941 q245_b
lemma q246_b:V 335545855 335545364 [21,1282,67109156,268436560,335544328] 4:=vaP 0x7ffffffff 0 0 [] vc
lemma q246:V 370741912536340 335545364 [68719476756,137438954752,1099847172096,17592253153540,70369012614160] 4:=vbP 0xc08b87b06a04942901 q246_b
lemma q247_b:V 603982335 67110948 [37,2306,67109140,536873056,603979784] 4:=vaP 0xffffffff 0 0 [] vc
lemma q247:V 441110925150500 67110948 [68719476772,137438955776,1100115607552,17592253153540,140738025228320] 4:=vbP 0xc08bc7b05a04942901 q247_b
def q242_t:vaa:=(.branch 62 (.branch 31 (.leaf (805319346,3,[50,268435984,805310624])) (.leaf (8663339,3,[35,8392736,8651017]))) (.branch 93 (.leaf (12595770,3,[50,8392736,12583448])) (.leaf (14695,3,[35,321,2373,6176]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q242_o:vz 834945023 293604401 q242_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q242_b:V 834945023 293604401 [51,3140,12845064,17039681,272631312,545265696,822083712] 8:=vdP 0xffffffffffffffffffffffff 142971416741920 156374987053153 [(12861311,7),(822099959,7),(834944972,7),(285222871,5),(553662951,5),(562311595,5),(805322422,5),(817902266,5)] (vj (van q242_t) q242_o) (bc (vbP 0x1414024436042c55c670774978a88b8cc5cd90e711492993a17a588d989da1e89f9a3a65a27 q243) (bc (vbP 0x681902683947a08949b0ab8dbcec19c1bc26c2dc2fc30 q244) (bc (vbP 0x3c34444c74c854948a7cb60c84d3ce4504d28d37d4596957718999a1da5e9a0a22a64a67 q245) (bc (vbP 0x681902683947a08949b0ab8ec19c1bc26c2dc2f q246) (bc (vbP 0x681902683947a08949b0dbcec19c1bc26c2dc30 q247) (bc (vbP 0x812c26849084895cc94da0eb13bd8c19c1bbe5c26be9c30 q247) (bc (vbP 0x20214368690874994a70ba0cb0db8ea1bc1ec25c26c2f q246) (bc (vbP 0x821032042c568858990a5cc94da0eb17bd871bc1dbe5b26c29bed q247) vc))))))))
lemma q242:V 498835516558449 293604401 [68719476785,137438956608,549768658944,1100333711360,4398063550529,70369016808464,140738033616928] 8:=vbP 0xc0ebcdb8aa89a089c4943902 q242_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q241_b:V 869138431 327683121 [55,3272,13369600,17043521,34087042,272647184,545294368,855638528] 9:=vaP 0x3fffffffffffffffffffffffffffffffffffff 32 32 [(835051389,9)] (bc (vbP 0x9039449c9a0aa8db8fbd0c11 q242) vc)
lemma q241:V 507631643659507 327683121 [68719476787,137438956736,549769183232,1100367265792,4398063550529,8796127101058,70369016808464,140738033616928] 9:=vbP 0xc11bd0b8facea8da0a9c9944903 q241_b
lemma q250_b:V 57996217743 2156399616 [3456,14155776,2148008065,17184064514,34368129028,57982058496] 6:=vaP 0x7fffffffffffff 0 0 [] vc
lemma q250:V 4043725868416 2156399616 [3456,14155776,57982058496,139586961536,566939878400,1133879756800] 6:=vbP 0xa44a039c2941 q250_b
def q249_t:vaa:=(.branch 31 (.leaf (26983,3,[35,321,2373,10272])) (.branch 62 (.leaf (18263,3,[19,321,1092,1552])) (.leaf (18263,3,[19,1349,1552]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q249_o:vz 822312959 285219889 q249_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q249_b:V 822312959 285219889 [51,3140,200712,16781633,268502544,537012256,822083712] 8:=vdP 0xffffffffffffffffffffffff 2233928386592 2443359164513 [(822112247,7),(822309819,7),(822312908,7),(87903,5),(285231063,5),(162159,5),(553675239,5)] (vj (van q249_t) q249_o) (bc (vbP 0x681902683947a08949b0ab8ebcfc19c1bc26c2dc2fc30 q244) (bc (vbP 0x7828848c890998aa0ea4f91f9a3a24 q243) (bc (vbP 0x4c35045875885ca30b60c7cd80e88f8d19527d45d58d77189d9a1da5e9e0963a649e6a28a69 q250) (bc (vbP 0x1412c214368474574690790994aa0ba0cb0dbcfc11b1bc1ea25c26b29c30 q247) (bc (vbP 0x681902683947a08949b0ab8fc19c1bc26c2dc2f q246) (bc (vbP 0x681742683904947949a0db0ebcfc12a1bc1ec25a26c29c2dc30 q247) (bc (vbP 0x681902683947a08949b0ebcfc19c1bc26c2dc30 q247) vc)))))))
lemma q249:V 498560626007153 285219889 [68719476785,137438956608,274878107648,1100333711360,4398063292481,70369012679696,140738025359392] 8:=vbP 0xc0fbceb8aa89a08984943902 q249_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q248_b:V 857735167 318774321 [55,3272,209152,16797761,33595522,268764176,537528352,855638528] 9:=vaP 0xffffffffffffffffffffffffffffffffffff 32 32 [(824139645,9)] (bc (vbP 0x903944989a0aa8fb93bd4c15 q249) vc)
lemma q248:V 507356752592115 318774321 [68719476787,137438956736,274878115840,1100367265792,4398063292481,8796126584962,70369012679696,140738025359392] 9:=vbP 0xc15bd4b93ad0a8fa0a989944903 q248_b
lemma q252_b:V 596524031 59250688 [2241,143362,9175044,17043536,34087072,545392896,587202568] 7:=vaP 0xfffffffffffffffffffff 0 0 [] vc
lemma q252:V 437468785424576 59250688 [137438955712,274878050304,549764988928,1100098830336,4398063554624,8796127109248,140738033747968] 7:=vbP 0xc0abc9ac6a85a049c3982941 q252_b
lemma q253_b:V 835132927 293608448 [3137,200706,12845060,17043536,272696352,545392768,822083592] 7:=vaP 0xfffffffffffffffffffff 0 0 [] vc
lemma q253:V 499041675189312 293608448 [137438956608,274878107648,549768658944,1100333711360,4398063554624,70369016873984,140738033747968] 7:=vbP 0xc09bc8b86a85a049c3982941 q253_b
def q254_t:vaa:=(.branch 62 (.branch 31 (.leaf (553698085,3,[37,16777729,536887328,553648384])) (.leaf (553698085,3,[37,16777729,553664800]))) (.branch 93 (.leaf (50378512,3,[12304,16781824,33563648,50331904])) (.branch 124 (.leaf (50366215,3,[16777729,33555463,50331904])) (.leaf (51821,3,[37,577,2633,18464])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q254_o:vz 587399167 50337825 q254_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q254_b:V 587399167 50337825 [39,2248,143376,16781889,33563778,537020448,587202816] 7:=vdP 0xfffffffffffffffffffff 0 0 [] (vj (van q254_t) q254_o) vc
lemma q254:V 436987739912419 50337825 [68719476771,137438955712,274878050304,1100098830336,4398063292481,8796126584962,140738025359392] 7:=vbP 0xc10bcfacba8aa09985944903 q254_b
lemma q255_b:V 5111807 529425 [23,1224,77856,266817,534658,4277264,4980992] 6:=vaP 0x7ffffffffffffffffff 0 0 [] vc
lemma q255:V 366068657632467 529425 [68719476755,137438954688,274877984768,549760794624,4398046777409,8796093554818,70368748438544] 6:=vbP 0xc10b8facca8a9c9986944903 q255_b
lemma q256_b:V 323749375 319292416 [1217,4980738,17039432,34078864,272630816,318767108] 6:=vaP 0x7fffffffffffff 0 0 [] vc
lemma q256:V 366824890565824 319292416 [137438954688,549760794624,1099830394880,4398063550528,8796127101056,70369016808448] 6:=vbP 0xc09b86ac5a84a039c2941 q256_b
def q251_t:vaa:=(.branch 93 (.branch 31 (.leaf (12603141,3,[3073,4195584,8391168,12582916])) (.branch 62 (.leaf (12603141,3,[3073,8391168,12584196])) (.leaf (285298970,3,[69634,16781328,268501248,285212680])))) (.branch 124 (.leaf (8932005,3,[526497,8391168,8912900])) (.branch 155 (.leaf (805326601,3,[3073,17665,268436736,805308936])) (.leaf (50360378,3,[12290,16781328,33562656,50331656])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q251_o:vz 869236735 327687168 q251_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q251_b:V 869236735 327687168 [3265,208898,13369348,17043536,34087072,272696576,545393152,855638024] 9:=vdP 0xffffffffffffffffffffffffffffffffff 2233928386592 2373548644449 [(596540159,8),(835149663,8),(855867387,8),(869233470,8),(852193199,7),(13598711,7),(323765757,7)] (vj (van q251_t) q251_o) (bc (vbP 0x9419829c3a04a85ac6bcac0f q252) (bc (vbP 0x9419829c3a04a85b89bcac0f q253) (bc (vbP 0x701402904945286747448989a0aa8b64dacfbd1c1d9a5a26aa7becc30 q254) (bc (vbP 0x9829c3a04a85ac6b89bcac0f q237) (bc (vbP 0x5017427036846469089899caa0bacc44e40fb115d4595bd7adaa1bc1d91ea25a27c28be9c2cbedc30 q238) (bc (vbP 0x5c14429032c59465874089899caa8c4cdacfb92c189e59a6aa8bacc2f q255) (bc (vbP 0x9419c3a04a85ac6b89c0f q256) vc)))))))
lemma q251:V 507837802298560 327687168 [137438956736,274878115840,549769183232,1100367265792,4398063554624,8796127109248,70369016873984,140738033747968] 9:=vbP 0xc0fbcab89ac6a85a049c3982941 q251_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q257_b:V 835190783 293608497 [51,3140,200712,12845184,17044033,272704528,545409056,822083840] 9:=vaP 0x7fffffffffffffffffffffffffffffffff 32 32 [(822345599,9)] (bc (vbP 0x902943984a09a8ab8ebcfc10 q249) vc)
lemma q257:V 499110394666097 293608497 [68719476785,137438956608,274878107648,549768658944,1100333711360,4398063554625,70369016874000,140738033748000] 9:=vbP 0xc10bcfb8ea8aa099c8984943902 q257_b
def q258_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (306889472,3,[4718848,34095104,272662528,301990400])) (.leaf (235573,3,[21,6145,69664,98320]))) (.branch 93 (.leaf (51268352,3,[17565952,34095104,50332160])) (.leaf (167005,3,[21,3145,33808])))) (.branch 186 (.branch 155 (.leaf (302170646,3,[33570838,268468240,301990400])) (.leaf (302171784,3,[33571976,268469248,301990400]))) (.branch 217 (.leaf (235573,3,[21,6145,102448])) (.leaf (306889472,3,[34095104,273187072,301990400])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q258_o:vz 324009983 319296529 q258_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q258_b:V 324009983 319296529 [23,1224,77856,4980992,17045569,34103426,272729104,318767616] 8:=vdP 0xffffffffffffffffffffffffffffffff 0 0 [] (vj (van q258_t) q258_o) vc
lemma q258:V 367168488027347 319296529 [68719476755,137438954688,274877984768,549760794624,1099830394880,4398063554625,8796127109250,70369016874000] 8:=vbP 0xc12b90acfa8ca0a9c9986944903 q258_b
def q259_t:vaa:=(.branch 62 (.branch 31 (.leaf (8654057,3,[41,262273,8389664,8650816])) (.leaf (8654057,3,[41,8389664,8650945]))) (.branch 93 (.leaf (8916330,3,[524586,8389664,8912960])) (.leaf (138425,3,[41,4225,132128,136240]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q259_o:vz 10387455 8917029 q259_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q259_b:V 10387455 8917029 [47,159760,266369,532738,1065476,8520736,10223680] 7:=vdP 0xfffffffffffffffffffff 0 0 [] (vj (van q259_t) q259_o) vc
lemma q259:V 453892154224679 8917029 [68719476775,274878066688,549766037504,4398046777345,8796093554690,17592187109380,140737496875040] 7:=vbP 0xc0cbcbb0aac9a889c7985904 q259_b
lemma q260_b:V 13434879 8916017 [55,3272,262721,528514,4203536,8407072,13369600] 7:=vaP 0x7ffffffffffffffffffffff 0 0 [] vc
lemma q260:V 506531276393715 8916017 [68719476787,137438956736,549769183232,4398046773313,8796093546626,70368748373008,140737496746016] 7:=vbP 0xc10bcfb8eacda8a9c9944903 q260_b
def q231_t:vaa:=(.branch 682 (.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (439369750,3,[34603030,270532624,302006272])) (.leaf (781730304,3,[8913408,35127296,645939200]))) (.branch 93 (.leaf (1008749576,3,[3080,270533632,603981824,805322752])) (.branch 124 (.leaf (216010248,3,[3080,14681600,75499520])) (.leaf (211288614,3,[1572902,8913408,75497504]))))) (.branch 248 (.branch 186 (.leaf (303128854,3,[34611222,268501008,302006272])) (.branch 217 (.leaf (1008749576,3,[3080,270533632,872433664])) (.leaf (216010248,3,[3080,6292480,12583424,75499520])))) (.branch 279 (.leaf (421577800,3,[1096,16810048,270533632,285229056])) (.branch 310 (.leaf (1008746548,3,[52,270532624,872431648])) (.leaf (1038405192,5,[3144,29655616,274727936,612370432,822099968])))))) (.branch 496 (.branch 403 (.branch 372 (.leaf (421643592,3,[16811080,270599168,285229056])) (.leaf (426103552,3,[69888,17076224,275055104,285229056]))) (.branch 434 (.leaf (136417557,3,[21,36865,69888,2162704])) (.branch 465 (.leaf (185647111,3,[7,16809985,34603010,50348032])) (.leaf (185647111,3,[16809985,34603015,50348032]))))) (.branch 589 (.branch 527 (.leaf (439370888,3,[34604168,270533632,302006272])) (.branch 558 (.leaf (216007220,3,[52,14680592,75497504])) (.leaf (201361517,3,[37,34889,67110944])))) (.branch 620 (.leaf (211288614,3,[38,1572866,8913408,75497504])) (.branch 651 (.leaf (140805725,3,[21,1096,4489793,6292496])) (.leaf (211290798,4,[38,2048,1575050,8913408,75499552]))))))) (.branch 1023 (.branch 837 (.branch 744 (.branch 713 (.leaf (439369750,3,[22,34603010,270532624,302006272])) (.leaf (201494821,3,[37,36865,135424,67239968]))) (.branch 775 (.leaf (444088832,3,[35127296,274726912,275251712,302006272])) (.branch 806 (.leaf (1008749576,4,[3080,136315912,270533632])) (.leaf (456180959,5,[16810049,34603159,34604255,270533648,318783488]))))) (.branch 930 (.branch 868 (.leaf (210012781,4,[37,297033,8684097,75499552])) (.branch 899 (.leaf (755023909,4,[37,620773408,738213924])) (.leaf (77275446,3,[1581110,8978448,75628576])))) (.branch 961 (.leaf (1008749576,4,[3080,738215944,872433664])) (.branch 992 (.leaf (1038405192,5,[17075272,29655616,274727936,612370432,822099968])) (.leaf (755023909,3,[37,16809985,134250501,620773408])))))) (.branch 1209 (.branch 1116 (.branch 1054 (.leaf (201494821,4,[37,36865,135424,134254853])) (.branch 1085 (.leaf (421577800,4,[1096,16810048,136348744,270533632])) (.leaf (439369750,4,[34603030,137363478,270532624])))) (.branch 1147 (.leaf (216007220,4,[52,75497504,201326628])) (.branch 1178 (.leaf (201494821,4,[37,36865,134250501])) (.leaf (211585775,6,[39,294977,1870027,9175552,75499552]))))) (.branch 1302 (.branch 1240 (.leaf (211290760,4,[8913408,75499520,209715712])) (.branch 1271 (.leaf (136348765,3,[21,32833,33865,2098192])) (.leaf (210010661,4,[37,75497504,201326628])))) (.branch 1333 (.leaf (186434048,3,[17072128,17596928,35127296,50348032])) (.branch 1364 (.leaf (185659648,3,[16814080,34615296,50348032])) (.leaf (210010661,3,[37,8684033,75497504,201326628]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q231_o:vz 1073741823 327687217 q231_t=true:=by decide +kernel
def q231_k:Nat→List W→Nat:=va0 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xc8482251621e2002c73080064241128820845d1930151032722bbc60148928ce002343460802c648311206014892ad00c0257bc99c90f081302024d909b2d00c025190914da6cc3137de1026041a7842001805224a68c1005864c05570864865d1930044c300221b4670011a1a3044881621800e2c43001c410c88a9965d30032438a90f7933921e10201a1920c44819c01c10f0813020908b08b0c98022619c01c10f081302174c21001a304016 0x250201200004120000000001280000015011004000000009c0000012800000340420002c00001120000001280000025020918900000302000c101b000000250000004a040201040000604021800000000004a000000580000013000000150000004c00000094000001a02100488020100020000001c000000a800111000201089000003120000001a000004480000181000003020108100b001800260000181000003020044010002100016 0x848201042060000432080024000100000804109001000001201040004800848000201060002c0402010000048008100800103890480b0012020044800825004020000910920840025c410020410600000000120020840000800004000000044800300004000221240700108102004000420000e04020004000480081049000204208000712090081000080100804000c008004080100080080080088020001c00c004080100010c000010200010 0x48000200600800008600000600001200008449190004000072232c40040028c000024204000202082112000108800800800520c00800d001200024100102c004024010904820840137c810020010680200000422004080004000c044500448241011004001000208024000101200400006008000084000080008880106502002200800041801001a0020101020040001800400d00120009002000048000200900100090002001340200012004000 0xc000024000000000c010000000000000200410000000000230080000000000000000000000000408010004004882a50040204900100000000000000000000000000090010404080104000000001200400008040040480100000440100006004100900004000000000000000000000000000000000c0100000108008110040000000000092002000000000011004000090010000000000000000000000000000000000c0010000000000000000000 0x1200208000000000000000000000000000000000000000000000006200800000000000000000000000000000000004c01000000000000000000000000000000000002400410000000000000000000000000000000000000000000000000000000000000000000000000000000c401000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3000000060000000c000000200000003000000080000001800000020000000400000008000000100000002000000030000000a000000100000001800000040000000800000014000000200000003000000060000000c000000200000003000000060000000c000000180000003000000060000000c0000001800000030000000600000014000000180000003000000060000000c000000180000003000000060000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q231_b:V 1073741823 327687217 [55,3272,209152,13369856,17076289,35135618,274793488,612501536,855654400] 11:=vdP 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 156373879232609 [(1073738551,10),(1073532671,10),(1060371967,10),(1073741768,10),(1038606205,10),(461240287,9),(211729391,8),(217878271,8)] (vj q231_k q231_o) (bc (vbP 0x9039899caa0fa90ad5b96bdbc1c q232) (bc (vbP 0x9039449caa0fa90ad5b96bdbc1c q241) (bc (vbP 0x903944989a0fa90ad5b96bdbc1c q248) (bc (vbP 0x9449899caa0fa90ad5b96bdbc1c q251) (bc (vbP 0x9039449899caa0fa90b96bdbc1c q257) (bc (vbP 0x9039449899caa0fa90ad5b96c1c q258) (bc (vbP 0x5c14422c33849079889c9a8aacc4cd98fb10915bdbc1cbe5be7b28b2cbed q259) (bc (vbP 0x9039449caa90ad5b96bdbc1c q260) vc))))))))
lemma q231:V 507906521775347 327687217 [68719476787,137438956736,274878115840,549769183232,1100367265792,4398063554625,8796127109250,70369016874000,140738033748000] 11:=vbP 0xc1cbdbb96ad5a90a0f9ca989944903 q231_b
lemma q263_b:V 323764223 319292437 [23,1224,4980768,17039937,34080898,272634896,318767360] 8:=vaP 0xffffffffffffffffffffffff 0 0 [] vc
lemma q263:V 366893610042579 69038769169 [68719476755,137438954688,549760794624,1099830394880,4398063550529,8796127101058,70369016808464] 8:=vbP 0xc0eb8dacca8aa099c6944903 q263_b
lemma q264_b:V 596523007 59248677 [39,143368,9175056,17043585,34087170,545391136,587202624] 8:=vaP 0xffffffffffffffffffffffff 0 0 [] vc
lemma q264:V 437400065945635 68778725409 [68719476771,274878050304,549764988928,1100098830336,4398063554561,8796127109122,140738033745952] 8:=vbP 0xc0bbcaac9a88a079c5984903 q264_b
lemma q265_b:V 869011455 327680113 [55,13369352,17039489,34078978,272630288,545260576,855638080] 8:=vaP 0x7ffffffffffffffffffffffff 0 0 [] vc
lemma q265:V 507494204702771 1099839307825 [68719476787,549769183232,1100367265792,4398063550465,8796127100930,70369016807440,140738033614880] 8:=vbP 0xc0cbcbb8aac9a88a079c4903 q265_b
def q262_t:vaa:=(.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (285300104,3,[69640,16781568,268502016,285212800])) (.leaf (285300104,3,[16781568,268506120,285212800]))) (.branch 93 (.leaf (302007958,4,[33554946,33554966,268436496,301990016])) (.branch 124 (.leaf (306726614,6,[22,4718656,34079234,272630800,301990016])) (.leaf (306726592,3,[34079232,272647360,273155136,301990016]))))) (.branch 248 (.branch 186 (.leaf (51135431,6,[7,786496,17039623,34079234,50331776])) (.branch 217 (.leaf (8931942,3,[524838,8390688,8407140,8912960])) (.leaf (50361231,6,[7,12296,16781569,33563138,50331776])))) (.branch 279 (.leaf (51135431,5,[17563969,34079234,34079239,50331776])) (.branch 310 (.leaf (306726594,3,[4718656,34079234,272630784,301990016])) (.leaf (50361224,3,[16781568,16793984,33567240,50331776])))))) (.branch 496 (.branch 403 (.branch 372 (.leaf (306726614,6,[22,4718656,34079234,272630806,301990016])) (.leaf (307062751,5,[23,34087426,273482832,301990016]))) (.branch 434 (.leaf (579357376,3,[16448,8912960,34079232,578816128])) (.branch 465 (.leaf (524358,3,[6,524290])) (.leaf (323766231,6,[23,21758273,34079234,306710034,318767232]))))) (.branch 589 (.branch 527 (.leaf (16798093,4,[4104,4109,16777344,16781569])) (.branch 558 (.leaf (302007958,5,[22,17942,33554946,268436496])) (.leaf (51135424,3,[278848,17563968,34079232,50331776])))) (.branch 620 (.leaf (50361231,5,[16781569,33563143,33567242,50331776])) (.branch 651 (.leaf (50361231,6,[7,12296,16781569,16798093,50331776])) (.leaf (306726614,5,[34079234,34079254,273155152,301990016])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q262_o:vz 869236735 327684149 q262_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q262_b:V 869236735 327684149 [55,208904,13369408,17043713,34087426,272696336,545392672,855638144] 10:=vdP 0x3fffffffffffffffffffffffffffffffffffff 133152 137313 [(323844063,9),(596540399,9),(869027831,9)] (vj (van q262_t) q262_o) (bc (vbP 0x1019039444073489c9a0a30ba8daceb8fc11593719c28ae9c2f q263) (bc (vbP 0x9039849c7a08a89acabccc0f q264) (bc (vbP 0x6017429037056469c7a08a89acab8bbccc0f5d4a25bec q265) vc)))
lemma q262:V 507769082818611 69047160881 [68719476787,274878115840,549769183232,1100367265792,4398063554561,8796127109122,70369016872976,140738033745952] 10:=vbP 0xc0fbccb8bacaa89a089c7984903 q262_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q261_b:V 1073741823 327687221 [55,3272,209152,13369856,17076289,35135618,274793488,612501536,855654400] 11:=vaP 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 [(1073738551,11)] (bc (vbP 0x9039899caa0fa90ad5b96bdbc1c q262) vc)
lemma q261:V 507906521775347 69047163953 [68719476787,137438956736,274878115840,549769183232,1100367265792,4398063554625,8796127109250,70369016874000,140738033748000] 11:=vbP 0xc1cbdbb96ad5a90a0f9ca989944903 q261_b
lemma q268_b:V 37086564351 2189953072 [35,2180,8912904,570425360,2181562754,34905000480,36507222080] 8:=vaP 0x1fffffffffffffffffff 0 0 [] vc
lemma q268:V 435100093778082 1101701580832 [68719476770,137438955648,549764726784,1100082053120,2235530477568,8798274584706,140772393355296] 8:=vbP 0xc0bbcaac9a47a059c4943901 q268_b
lemma q269_b:V 596393983 59246881 [39,2248,9175056,17039937,34079874,545265696,587202816] 8:=vaP 0xffffffffffffffffffffffff 0 0 [] vc
lemma q269:V 437262626851043 1099570874401 [68719476771,137438955712,549764988928,1100098830336,4398063550529,8796127101058,140738033616928] 8:=vbP 0xc0ebcdacba8aa099c5944903 q269_b
lemma q270_b:V 38168182783 2197817393 [39,2248,587202576,1090519617,2181039234,34896615456,37580964096] 8:=vaP 0x7ffffffffffffffffffffff 0 0 [] vc
lemma q270:V 438949466081507 1101709445153 [68719476771,137438955712,1100098830336,2236604219392,4399137030209,8798274060418,140772384966688] 8:=vbP 0xc0ebcdacba8aa49a05944903 q270_b
lemma q271_b:V 38177343487 2206728241 [39,9175048,587202576,1090781313,2181562626,34904998432,37580963904] 8:=vaP 0xffffffffffffffffffffffff 0 0 [] vc
lemma q271:V 439361792114723 1101718356001 [68719476771,549764988928,1100098830336,2236604219392,4399137292289,8798274584578,140772393353248] 8:=vbP 0xc0bbcaac9a88a47a059c4903 q271_b
def q267_t:vaa:=(.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (8865057,3,[289,278529,8454176,8651776])) (.leaf (9143586,3,[557346,689410,8454176,8913920]))) (.branch 93 (.leaf (9151512,3,[557064,689152,8462360,8913920])) (.leaf (8865057,3,[289,410881,8454176,8668161])))) (.branch 186 (.branch 155 (.leaf (9146274,4,[557474,692098,8456224,8913920])) (.leaf (579572736,4,[136192,8913920,34111488,545325056,570429440]))) (.branch 217 (.leaf (596636982,5,[9176064,34111778,545325104,587206656])) (.branch 248 (.leaf (536875296,3,[536870944,536875008])) (.leaf (596112695,5,[291,25445381,545325104,587206656])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (579573026,4,[8913920,34111778,34247938,578883616])) (.leaf (8867681,4,[289,413505,8456224,8668225]))) (.branch 372 (.leaf (9154200,4,[557192,691840,8464408,8913920])) (.leaf (9151512,3,[557064,697352,8462360,8913920])))) (.branch 465 (.branch 434 (.leaf (537086817,3,[289,19009,536938528])) (.leaf (9143586,3,[557346,689442,8454176,8913920]))) (.branch 496 (.leaf (9145984,3,[557184,691840,8456192,8913920])) (.branch 527 (.leaf (579575424,5,[8913920,34114176,545327104,570429440])) (.leaf (9145984,3,[559744,689792,8456192,8913920])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q267_o:vz 596639743 59250729 q267_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q267_b:V 596639743 59250729 [291,2752,8220,9176064,17055813,34111626,545327152,587206656] 10:=vdP 0x7fffffffffffffffffffffffffffffffff 8521760 8788065 [(579583930,9),(596631523,9),(587463679,9),(596636991,9)] (vj (van q267_t) q267_o) (bc (vbP 0x7c48c590994a9cba0da4ead0bd1c12 q268) (bc (vbP 0x90994a9cba0da8fad0bd1c12 q269) (bc (vbP 0x7837c48c590994aa0da4ea8fad0bd1c12 q270) (bc (vbP 0x7837c48c59099cba0da4ea8fad0bd1c12 q271) vc))))
lemma q267:V 439499231070435 1101718358049 [68719476771,137438955712,549764988928,1100098830336,2236604219392,4399137292353,8798274584706,140772393355296] 10:=vbP 0xc12bd1ad0a8fa4ea0d9cb94a9098c57c4783 q267_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q266_b:V 55630102527 2475167281 [55,3272,13369600,855638528,1090789441,2181578882,17452532752,34905065504,54760837120] 11:=vaP 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 [(38177569775,11)] (bc (vbP 0x9039449c9a0aa4da8eacfbd1c12 q267) vc)
lemma q266:V 509885427748083 1101986794545 [68719476787,137438956736,549769183232,1100367265792,2253784088576,4399137292353,8798274584706,70386196677648,140772393355296] 11:=vbP 0xc12bd1b90acfa8ea4da0a9c9944903 q266_b
def q274_t:vaa:=(.branch 93 (.branch 31 (.leaf (10662992,4,[163856,2130944,8523776,10485824])) (.branch 62 (.leaf (10127,4,[13,388,770,1544])) (.leaf (58525,4,[16525,33800,49168])))) (.branch 124 (.leaf (177209,4,[33800,135209,163856])) (.branch 155 (.leaf (179730,4,[34304,137730,163856])) (.leaf (162194,4,[2306,16768,137216,147472])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q274_o:vz 11730943 8404215 q274_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q274_b:V 11730943 8404215 [45,2818,180240,1065348,2131464,8525856,11534400] 8:=vdP 0xffffffffffffffffffffffff 0 0 [] (vj (van q274_t) q274_o) vc
lemma q274:V 476019827067692 476019823740964 [68719476780,137438956288,274878087168,549767348224,17592187109636,35184374219272,140737496877088] 8:=vbP 0xc0ebcdb4bb089c7985942901 q274_b
lemma q275_b:V 13962106879 8589940727 [15,53264,3407904,1074008193,4296032516,8592065032,13958643776] 8:=vaP 0xffffffffffffffffffffffff 0 0 [] vc
lemma q275:V 341755919912973 341750547746821 [68719476749,274877960192,549759221760,2212981899264,4399120519169,17596482076676,35192964153352] 8:=vbP 0xc0bb4ab09a88a479c6985902 q275_b
lemma q277_b:V 44023422975 8589942199 [43,2628,1073742017,8589935368,34359741472,44023414800] 7:=vaP 0x7fffffffffffff 0 0 [] vc
lemma q277:V 464244088769129 464208655288353 [68719476777,137438956096,2243046670336,4399120252993,35192962023944,140771848095776] 7:=vbP 0xc0dbcbb49a88a45943902 q277_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q276_b:V 47256190975 8598338807 [45,2818,11534352,4296016260,8592033288,34368133152,47244640320] 8:=vaP 0x7ffffffffffffffffffffff 32 32 [(47244656623,8)] (bc (vbP 0x81782903207948a49a8bb4dbce81fc21c26c2bc2ec30 q277) vc)
lemma q276:V 477991216876332 477952559024164 [68719476780,137438956288,549767348224,2246267895808,17596482060548,35192964121096,140771856484384] 8:=vbP 0xc0ebcdb4bb08a479c5942901 q276_b
lemma q278_b:V 39738301439 8395455 [2369,151554,9699332,1074008144,4296032544,34368260224,39728447496] 8:=vaP 0x7ffffffffffffffffffffffff 0 0 [] vc
lemma q278:V 447403531852096 447363801946112 [137438955840,274878058496,549765513216,2238751703040,4399120519232,17596482076928,140771856615424] 8:=vbP 0xc0abc8b06a85a449c3982941 q278_b
def q273_t:vaa:=(.branch 186 (.branch 93 (.branch 31 (.leaf (5145704,4,[104,164864,294920,655392])) (.branch 62 (.leaf (4580355,4,[50176,81921,294914,303107])) (.leaf (5153810,4,[164864,294914,303122,655376])))) (.branch 124 (.leaf (4580355,4,[8195,50176,81921,294914])) (.branch 155 (.leaf (5145704,4,[164864,294920,655464])) (.leaf (4572236,4,[50176,81996,294920]))))) (.branch 279 (.branch 217 (.leaf (15638144,4,[164864,2392576,11147904])) (.branch 248 (.leaf (14376320,4,[148480,1130752,10099072])) (.leaf (327695,4,[3,12,65541])))) (.branch 341 (.branch 310 (.leaf (5153810,5,[8210,164864,294914,4498434])) (.leaf (5148288,5,[2688,164864,657408,4852864]))) (.branch 372 (.leaf (4580355,5,[8195,50176,294914,4498434])) (.leaf (14376320,5,[256,148480,1130752,9046400,9441280]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q273_o:vz 16777215 13450470 q273_t=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q273_b:V 16777215 13450470 [108,2944,8211,181248,1130757,2392586,9046064,11538432] 10:=vdP 0xfffffffffffffffffffffffffffffffffff 545392672 562436193 [(16769004,9),(5238783,9),(16595967,9),(16774271,9),(16777107,9)] (vj (van q273_t) q273_o) (bc (vbP 0x90794898b9cdb11b53bd4c17 q274) (bc (vbP 0x14130250554678780884990a98b9cc9cda4e84f910a91b12b13b54855916c1785f9219e29e59e7b6bb6d q275) (bc (vbP 0x8018428c59079489cda4eb11b53bd4c17 q276) (bc (vbP 0x14178280584690798b5cd9ce50f550a51a92a93b14b57c1881f861c27c28c2ab2bc2dc2e q275) (bc (vbP 0x1817828052478c894a98b78d9ce94fa50a91812553b14bd6c17a5f9619649e7a68bebbed q278) vc)))))
lemma q273:V 478266094963500 478227436931108 [68719476780,137438956288,274878087168,549767348224,2246267895808,17596482076932,35192964153864,140771856615456] 10:=vbP 0xc17bd4b53b11a4e9cd98b9489078c5842801 q273_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q272_b:V 48385490943 8653454519 [47,2896,184448,11797504,1074073665,4296556804,8596259336,34385037344,48318390272] 11:=vaP 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 [(47311417278,11)] (bc (vbP 0x9029459889cba4eb14b57bd9c1a q273) vc)
lemma q272:V 482665215482733 482625483446309 [68719476781,137438956352,274878091264,549767610368,2247341637632,4399120519233,17596482076932,35192964153864,140771856615456] 11:=vbP 0xc1abd9b57b14a91a4e9cb988945902 q272_b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=vao 4095 13 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = 17452565520 then 70386196743184 else if w = 34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(290408508686531,8933531975681,6),(351912440366161,281474976711697,6),(80318887886848,71470714191872,8),(3489409272896,2199308471296,8),(158398403840422,17660914436132,8),(145204841689123,140806258167841,8),(300166775046150,281475077373956,6),(286422783493184,4947802326016,6),(145204875251749,140737572245541,8),(158398407511348,17592194436148,8),(283193542967330,282643250282528,7),(316728070897674,35253092089856,6),(492649941766193,492581217636401,8),(422830949531683,282093460914209,7),(141355976494193,549764205617,8),(27212922904614,274886819876,8),(290545947664390,9070970929156,6),(290683386672339,8796093027345,8),(154756858130432,145135594115072,8),(71606013527251,137757721617,8),(228836729949440,158330009947136,7),(422281184544865,281474976712737,6),(321950751436811,321675871129601,8),(46258945261578,8875549917184,6),(292480833028096,281485714653184,6),(308138135281664,17867064475648,6),(366137695875072,70369063473152,8),(438192973809856,4400202909696,8),(323540960186368,288080636416000,6),(9277129434258,9139690406928,7),(297421117325312,6599217774592,6),(10101813412035,9002301784065,7),(308069414236615,290477228167173,8),(13881339282624,5085241803776,7),(72156268465152,1649544268800,7),(295356315993299,687195292689,8),(5704270219361,1236967360545,7),(10514659278882,1168273571872,7),(369642065450325,299273321190421,8),(391632298022489,35184372093969,8),(501652193484800,492856096063488,7),(6116084547587,618526146561,7),(184993536188416,149808627056640,7),(282987090482240,281475261928448,7),(15533822968003,13333725970433,7),(284878218199073,3298551660577,7),(507906521775347,327687217,11),(507906521775347,69047163953,11),(509885427748083,1101986794545,11),(482665215482733,482625483446309,11)]) (by decide +kernel) (bc (voP q187) (bc (voP q188) (bc (vbP 0x4c17c364658788970c5cd8cf7527d76587da89d89e8e3ae5ba6ae9bacbef q189) (bc (vbP 0x28188470678a60c60d8d075289979e95fa62a24a26 q192) (bc (vbP 0x5c15c22c35075084cd50f5d2be5b26 q189) (bc (vbP 0x60108230360674744960c64d74e74f652659aa5be6beb q189) (bc (vbP 0x8108210368568764b69ab25b29bad q188) (bc (vbP 0x2811825874885939e6aeb q187) (bc (vbP 0x30110360530638768b60c38d68f61261375769875baa5be8beb q195) (bc (vbP 0x5c15c32c5587589513be5b28 q195) (bc (voP q171) (bc (vbP 0x4c14c45474c8554965b66b6c q187) (bc (voP q196) (bc (voP q200) (bc (voP q195) (bc (voP q201) (bc (vbP 0x8138734838e9a6 q187) (bc (voP q205) (bc (voP q208) (bc (vbP 0x6411426057067072c864b60c61371765871aa25a26a28bef q195) (bc (voP q209) (bc (vbP 0x1452cbbef q188) (bc (voP q210) (bc (vbP 0x1021047c57ca84bae5b66b6abacbae q137) (bc (vbP 0x4c17c554784b7d6ae5aeabac q188) (bc (voP q211) (bc (voP q212) (bc (vbP 0x5c14844c58c75c878a7cb48c48d8d05d14d37947d88e09e5a66bebb6cbeebef q213) (bc (vbP 0x78830ba8c78d790a54997c18a9f860a62aa3b64c2ac2bc2e q49) (bc (vbP 0x2814021032851c7348409aa5ae6b27aebb2c q214) (bc (vbP 0x553594796797a987dc79dadea9fa629e3c24aa8aeaaeb q21) (bc (voP q215) (bc (voP q216) (bc (voP q220) (bc (vbP 0x58970c698ba6b28be9 q209) (bc (voP q221) (bc (vbP 0x20128668768968b60c71971bb25aa6ba9bebbedbef q209) (bc (vbP 0x2022864cb64c65469871a71b965ae6b28ba9becbedbef q209) (bc (voP q227) (bc (voP q213) (bc (voP q229) (bc (vbP 0x20128248960b48c69471975a75d965aa6b28ba9beb q209) (bc (vbP 0x6c17426433c74483496ce75065275a75c9a6b6bbecbed q214) (bc (voP q230) (bc (vbP 0x2814827887937d47977dfaa6ae8aea q220) (bc (vbP 0x816037846067498ca60c7998dfb25b69beab6dbee q179) (bc (voP q231) (bc (voP q261) (bc (voP q266) (bc (voP q272) vc)))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll:vc1 ve 14:=finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vhk : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[6,8]⟩,⟨.or,[12,3]⟩,⟨.and,[6,2]⟩,⟨.or,[7,0]⟩,⟨.or,[15,9]⟩,⟨.or,[11,4]⟩,⟨.or,[14,17]⟩,⟨.or,[5,10]⟩,⟨.or,[19,18]⟩,⟨.or,[18,15]⟩,⟨.or,[1,16]⟩,⟨.or,[10,13]⟩,⟨.and,[22,20]⟩,⟨.and,[21,23]⟩,⟨.or,[25,24]⟩],26⟩
end PEqualNP.Outside.V_meta_125396__k15_aux
theorem PEqualNP.Outside.V_meta_125396__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11266432053 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11266432053 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125396__k15_aux.vhk, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125396__k15_aux.vhk], by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125396__k15_aux.lower PEqualNP.Outside.V_meta_125396__k15_aux.vgAll C hf rb hr
