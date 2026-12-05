import Mathlib

namespace PEqualNP.Outside.L_lib_25415

private lemma addHom_zmod_smul {k : ℕ} [NeZero k] {M : Type*} [AddCommGroup M] [Module (ZMod k) M]
    (φ : M →+ ZMod k) (c : ZMod k) (m : M) : φ (c • m) = c * φ m := by
  have hc : c = (c.val : ZMod k) := (ZMod.natCast_zmod_val c).symm
  rw [hc, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]

private def zmodEmbed {d k : ℕ} (hdvd : d ∣ k) : ZMod d →+ ZMod k :=
  ZMod.lift d ⟨zmultiplesHom (ZMod k) ((k / d : ℕ) : ZMod k), by
    simp only [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul,
      Nat.mul_div_cancel' hdvd, ZMod.natCast_self]⟩

private lemma zmod_embed_ne_zero {d k : ℕ} [NeZero d] [NeZero k] (hdvd : d ∣ k) (z : ZMod d) (hz : z ≠ 0) :
    zmodEmbed hdvd z ≠ 0 := by
  have hz_eq : z = (z.val : ZMod d) := (ZMod.natCast_zmod_val z).symm
  have hval_pos : 0 < z.val := by
    by_contra h0
    have hz0 : z.val = 0 := by omega
    apply hz
    rw [hz_eq, hz0, Nat.cast_zero]
  have hval_lt : z.val < d := ZMod.val_lt z
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm_pos : 0 < k / d := by
    have hd_le : d ≤ k := Nat.le_of_dvd hk_pos hdvd
    exact Nat.div_pos hd_le (Nat.pos_of_ne_zero (NeZero.ne d))
  have hval_map : zmodEmbed hdvd z = ((z.val * (k / d) : ℕ) : ZMod k) := by
    rw [zmodEmbed]
    conv_lhs => rw [hz_eq, ← Int.cast_natCast z.val]
    rw [ZMod.lift_coe]
    simp only [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  rw [hval_map]
  intro hzero
  have hkdvd : k ∣ z.val * (k / d) := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  have hdm : d * (k / d) = k := Nat.mul_div_cancel' hdvd
  have hkdvd' : d * (k / d) ∣ z.val * (k / d) := by rwa [hdm]
  have hddvd : d ∣ z.val := (Nat.mul_dvd_mul_iff_right hm_pos).1 hkdvd'
  have hd_le_v : d ≤ z.val := Nat.le_of_dvd hval_pos hddvd
  omega

private lemma exists_functional_separating {n k : ℕ} [NeZero k]
    (S : Submodule (ZMod k) ((Fin n → ZMod k) × ZMod k))
    (v : (Fin n → ZMod k) × ZMod k) (hv : v ∉ S) :
    ∃ φ : ((Fin n → ZMod k) × ZMod k) →+ ZMod k, (∀ u ∈ S, φ u = 0) ∧ φ v ≠ 0 := by
  classical
  let G := ((Fin n → ZMod k) × ZMod k) ⧸ S
  have : Finite G := Quotient.finite _
  obtain ⟨ι, _, d, hd, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let q : G := Submodule.Quotient.mk v
  have hq : q ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero S).1 h0)
  have heq : e q ≠ 0 := fun h0 => hq (e.injective (by rw [h0, map_zero]))
  have hex : ∃ i₀ : ι, e q i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply heq
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex
  have : NeZero (d i₀) := ⟨by have := hd i₀; omega⟩
  let proj : DirectSum ι (fun i => ZMod (d i)) →+ ZMod (d i₀) :=
    (DirectSum.component ℕ ι (fun i => ZMod (d i)) i₀).toAddMonoidHom
  have hproj_apply : ∀ y, proj y = y i₀ := fun _ => rfl
  have hdvd : d i₀ ∣ k := by
    let y : G := e.symm (DirectSum.of (fun i => ZMod (d i)) i₀ 1)
    have hky : k • y = 0 := by
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective S y
      rw [← hm]
      change k • S.mkQ m = 0
      rw [← map_nsmul]
      have hkm : k • m = 0 := by
        apply Prod.ext
        · funext i
          simp [nsmul_eq_mul, ZMod.natCast_self]
        · simp [nsmul_eq_mul, ZMod.natCast_self]
      rw [hkm, map_zero]
    have h1 : proj (e (k • y)) = 0 := by rw [hky, map_zero, map_zero]
    rw [map_nsmul, map_nsmul, hproj_apply] at h1
    have hey : e y i₀ = 1 := by
      simp [y, DirectSum.of_eq_same]
    rw [hey, nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff k (d i₀)).1 h1
  let emb : ZMod (d i₀) →+ ZMod k := zmodEmbed hdvd
  let φ : ((Fin n → ZMod k) × ZMod k) →+ ZMod k :=
    emb.comp (proj.comp (e.toAddMonoidHom.comp S.mkQ.toAddMonoidHom))
  refine ⟨φ, ?_, ?_⟩
  · intro u hu
    have h0 : S.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero S).2 hu
    simp [φ, h0]
  · change zmodEmbed hdvd (e q i₀) ≠ 0
    exact zmod_embed_ne_zero hdvd (e q i₀) hi₀

end PEqualNP.Outside.L_lib_25415

theorem PEqualNP.Outside.L_lib_25415 : ∀ (n k : ℕ), k ≠ 0 → ∀ R : Finset (Fin n → Bool),
  let b : Bool → ZMod k := fun v => if v then 1 else 0
  let inAff : (Fin n → Bool) → Prop := fun x =>
    ∃ w : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, w p) = 1 ∧ ∀ i : Fin n, (∑ p ∈ R, w p * b (p i)) = b (x i)
  ((∀ x : Fin n → Bool, inAff x → x ∈ R) ↔
    ∀ x : Fin n → Bool, x ∉ R →
      ∃ (a : Fin n → ZMod k) (t : ZMod k),
        (∀ p ∈ R, (∑ i : Fin n, a i * b (p i)) = t) ∧ (∑ i : Fin n, a i * b (x i)) ≠ t) := by
  intro n k hk R b inAff
  have : NeZero k := ⟨hk⟩
  let liftPt : (Fin n → Bool) → (Fin n → ZMod k) × ZMod k := fun p => (fun i => b (p i), 1)
  let S : Submodule (ZMod k) ((Fin n → ZMod k) × ZMod k) := Submodule.span (ZMod k) (R.image liftPt : Set _)
  have hinAff_iff : ∀ x : Fin n → Bool, inAff x ↔ liftPt x ∈ S := by
    intro x
    constructor
    · rintro ⟨w, hsum, hcoord⟩
      have heq : liftPt x = ∑ p ∈ R, w p • liftPt p := by
        apply Prod.ext
        · funext i
          simp only [liftPt, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
          exact (hcoord i).symm
        · simp only [liftPt, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one]
          exact hsum.symm
      rw [heq]
      refine Submodule.sum_mem S (fun p hp => Submodule.smul_mem S (w p) ?_)
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem liftPt hp))
    · intro hx
      have hmem_span : ∀ v ∈ S, ∃ w : (Fin n → Bool) → ZMod k, v = ∑ p ∈ R, w p • liftPt p := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro u hu
          obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          refine ⟨fun q => if q = p then 1 else 0, ?_⟩
          simp [hpR]
        · exact ⟨0, by simp⟩
        · rintro x y _ _ ⟨wx, rfl⟩ ⟨wy, rfl⟩
          exact ⟨wx + wy, by simp [add_smul, Finset.sum_add_distrib]⟩
        · rintro c x _ ⟨wx, rfl⟩
          exact ⟨fun p => c * wx p, by rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun p _ => by rw [mul_smul])⟩
      obtain ⟨w, hw⟩ := hmem_span (liftPt x) hx
      refine ⟨w, ?_, ?_⟩
      · have h1 := congrArg Prod.snd hw
        simp only [liftPt, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one] at h1
        exact h1.symm
      · intro i
        have h1 := congrFun (congrArg Prod.fst hw) i
        simp only [liftPt, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at h1
        exact h1.symm
  constructor
  · intro hclosed x hxR
    have hxS : liftPt x ∉ S := fun hmem => hxR (hclosed x ((hinAff_iff x).2 hmem))
    obtain ⟨φ, hφS, hφx⟩ := PEqualNP.Outside.L_lib_25415.exists_functional_separating S (liftPt x) hxS
    let a : Fin n → ZMod k := fun i => φ (Pi.single i 1, 0)
    let t : ZMod k := - φ (0, 1)
    have hφ_eval : ∀ p : Fin n → Bool, φ (liftPt p) = (∑ i : Fin n, a i * b (p i)) - t := by
      intro p
      have hdecomp : liftPt p = (∑ i : Fin n, b (p i) • (Pi.single i (1 : ZMod k), (0 : ZMod k))) + (0, 1) := by
        apply Prod.ext
        · funext j
          simp [liftPt, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [liftPt, Prod.snd_sum]
      rw [hdecomp, map_add, map_sum]
      have hterm : ∀ i : Fin n, φ (b (p i) • (Pi.single i (1 : ZMod k), (0 : ZMod k))) = a i * b (p i) := by
        intro i
        rw [PEqualNP.Outside.L_lib_25415.addHom_zmod_smul, mul_comm]
      simp only [hterm, t, sub_neg_eq_add]
    refine ⟨a, t, ?_, ?_⟩
    · intro p hpR
      have h0 : φ (liftPt p) = 0 := hφS (liftPt p) (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem liftPt hpR)))
      rw [hφ_eval p, sub_eq_zero] at h0
      exact h0
    · intro heq
      apply hφx
      rw [hφ_eval x, heq, sub_self]
  · intro hsep x hinx
    by_contra hxR
    obtain ⟨a, t, hR, hx⟩ := hsep x hxR
    obtain ⟨w, hsum, hcoord⟩ := hinx
    apply hx
    calc ∑ i : Fin n, a i * b (x i)
        = ∑ i : Fin n, a i * (∑ p ∈ R, w p * b (p i)) := by
            congr 1; funext i; rw [hcoord i]
      _ = ∑ i : Fin n, ∑ p ∈ R, w p * (a i * b (p i)) := by
            congr 1; funext i; rw [Finset.mul_sum]; congr 1; funext p; ring
      _ = ∑ p ∈ R, w p * (∑ i : Fin n, a i * b (p i)) := by
            rw [Finset.sum_comm]; congr 1; funext p; rw [← Finset.mul_sum]
      _ = ∑ p ∈ R, w p * t := by
            refine Finset.sum_congr rfl (fun p hp => by rw [hR p hp])
      _ = (∑ p ∈ R, w p) * t := by rw [← Finset.sum_mul]
      _ = t := by rw [hsum, one_mul]
