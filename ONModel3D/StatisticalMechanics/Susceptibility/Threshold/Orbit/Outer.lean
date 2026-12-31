module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Reference
import Mathlib.Tactic.Ring

/-! Selection of a single reference width in the exterior range.
A large running maximum in the interior would have to grow strictly
at the next step. Once a fixed test exceeds the common threshold, every
later level is therefore a maximum on its full preceding history. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter
open scoped Topology

variable {D : ℕ → ℕ → ℕ → ℝ} {J : ℕ → ℕ} {W B c C : ℝ}

private noncomputable def score (d : ℕ → ℝ) (s : ℕ) (B : ℝ) (k : ℕ) : ℝ :=
  B^(k-s) * d k

private theorem history {d : ℕ → ℝ} {s k : ℕ} (hB : 0 < B)
    (h : c ≤ score d s B k) (hh : ∀ l, s ≤ l → l ≤ k →
      score d s B l ≤ C * score d s B k) : History d s k B c C := by
  refine ⟨h,fun l hl hk => ?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hB (l-s))
  refine (hh l hl hk).trans_eq ?_
  unfold score
  rw [show k-s = (k-l)+(l-s) by omega, pow_add]
  ring

private theorem advance (hB : 1 < B) (hw : ∀ i t k, D i t k ≤ W)
    (hr : RatioLaw D J B) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ i ≥ M, ∀ t ≥ M, ∀ k, t + 1 ≤ k → k < J i →
      (M : ℝ) ≤ score (D i t) (t+1) B k →
      (∀ l, t + 1 ≤ l → l ≤ k → score (D i t) (t+1) B l ≤ score (D i t) (t+1) B k) →
      score (D i t) (t+1) B k < score (D i t) (t+1) B (k+1) := by
  by_contra! he
  choose i hi t _ k hk hJ hh hm hbad using fun a : ℕ => he (a+1) (Nat.succ_pos a)
  have hb := zero_lt_one.trans hB
  have hp (a : ℕ) : 1 ≤ score (D (i a) (t a)) (t a+1) B (k a) :=
    le_trans (by exact_mod_cast (Nat.succ_pos a : 1 ≤ a+1)) (hh a)
  have hs (a : ℕ) : History (D (i a) (t a)) (t a+1) (k a) B 1 1 :=
    history hb (hp a) fun l hl hl' => (hm a l hl hl').trans_eq (one_mul _).symm
  have hd : Tendsto (fun a => k a - t a) atTop atTop := by
    refine tendsto_atTop.mpr fun l => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B^l*W))]
      with a ha
    by_contra! hn
    have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le (hp a))
      (pow_nonneg hb.le (k a - (t a+1)))
    refine ha.not_ge (le_trans ?_ ((hh a).trans (mul_le_mul
      (pow_le_pow_right₀ hB.le (by omega)) (hw ..) hp'.le (pow_nonneg hb.le _))))
    exact_mod_cast Nat.le_succ a
  have hi' : Tendsto i atTop atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_succ a).trans (hi a)) tendsto_id
  obtain ⟨v,b,_,hb',hbB,_,hlim⟩ := hr i t k hi' hd 1 1 zero_lt_one zero_lt_one
    (Eventually.of_forall fun a => ⟨hk a,(hJ a).le,hs a⟩)
  have hgt : B⁻¹ < (b^1)⁻¹ := by
    simpa only [one_div,pow_one] using one_div_lt_one_div_of_lt hb' hbB
  obtain ⟨r,hstep⟩ := ((hlim 1).eventually_const_lt hgt).exists
  let a := v r
  have hp' : 0 < D (i a) (t a) (k a) := pos_of_mul_pos_right (zero_lt_one.trans_le (hp a))
    (pow_nonneg hb.le _)
  have hlt : D (i a) (t a) (k a) < B * D (i a) (t a) (k a+1) := by
    exact (inv_mul_lt_iff₀ hb).mp ((lt_div_iff₀ hp').mp hstep)
  apply (hbad a).not_gt
  unfold score
  rw [show k a+1-(t a+1) = k a-(t a+1)+1 from by have := hk a; omega,
    pow_succ,mul_assoc]
  exact mul_lt_mul_of_pos_left hlt (pow_pos hb _)

private theorem reference_row {d : ℕ → ℝ} {s j h : ℕ} {M : ℝ} (hB : 1 < B)
    (hM : 0 < M) (ha : Antitone d)
    (hh : M ≤ B^h * d (s+h))
    (hs : ∀ k, s ≤ k → k < j → M ≤ score d s B k →
      (∀ l, s ≤ l → l ≤ k → score d s B l ≤ score d s B k) →
      score d s B k < score d s B (k+1)) :
    ∀ k, s ≤ k → k ≤ j → History d s k B (M / B^h) (B^h) := by
  intro k hk hk'
  have hb := zero_lt_one.trans hB
  have hp := one_le_pow₀ hB.le (n := h)
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image (Finset.Icc s k) (score d s B)
    ⟨k,Finset.mem_Icc.mpr ⟨hk,le_rfl⟩⟩
  obtain ⟨hls,hlk⟩ := Finset.mem_Icc.mp hl
  by_cases hm : M ≤ score d s B l
  · have he : l = k := hlk.eq_or_lt.resolve_right fun hlt =>
      (hs l hls (hlt.trans_le hk') hm (fun a hsa hal =>
        hmax a (Finset.mem_Icc.mpr ⟨hsa,hal.trans hlk⟩))).not_ge
        (hmax (l+1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hls,hlt⟩))
    subst l
    refine history hb ((div_le_self hM.le hp).trans hm) fun a ha ha' => ?_
    exact (hmax a (Finset.mem_Icc.mpr ⟨ha,ha'⟩)).trans
      (le_mul_of_one_le_left (hM.le.trans hm) hp)
  have hkt : k ≤ s+h := le_of_not_gt fun he => hm <|
    le_trans (by simpa only [score,Nat.add_sub_cancel_left] using hh :
      M ≤ score d s B (s+h)) (hmax (s+h) (Finset.mem_Icc.mpr ⟨Nat.le_add_right ..,he.le⟩))
  have hle : M / B^h ≤ d k := ((div_le_iff₀' (pow_pos hb h)).mpr hh).trans (ha hkt)
  have hlower : M / B^h ≤ score d s B k :=
    hle.trans (le_mul_of_one_le_left ((div_pos hM (pow_pos hb h)).le.trans hle)
      (one_le_pow₀ hB.le))
  refine history hb hlower fun a ha ha' => ?_
  exact (hmax a (Finset.mem_Icc.mpr ⟨ha,ha'⟩)).trans
    ((lt_of_not_ge hm).le.trans ((div_le_iff₀' (pow_pos hb h)).mp hlower))

/-- The width index `t` is fixed before taking the limit over lattice rows.
Only a bounded second moment, nesting, fixed-multiplier growth and the
one-step implication of the fixed-field ratio law enter the choice. -/
theorem reference (hB : 1 < B) (hw : ∀ i t, D i t 0 ≤ W) (ha : ∀ i t, Antitone (D i t))
    (hJ : Tendsto J atTop atTop) (hl : Launch D J B) (hr : RatioLaw D J B) :
    ∃ c C : ℝ, ∀ᶠ t in atTop, Reference (fun i => D i t) J (t+1) B c C := by
  obtain ⟨M,hM,hstep⟩ := advance hB
    (fun i t k => (ha i t (Nat.zero_le k)).trans (hw i t)) hr
  obtain ⟨h,N,hN⟩ := hl M
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hb := pow_pos (zero_lt_one.trans hB) h
  refine ⟨M / B^h,B^h,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N] with t ht ht'
  refine ⟨hB,div_pos hp hb,hb,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,
    hJ.eventually (eventually_ge_atTop (t+1+h))] with i hi hi' hj
  exact reference_row hB hp (ha i t) (hN i hi' t ht' hj) (hstep i hi t ht)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
