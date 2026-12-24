module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Variation
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Smooth
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeVariation

/-! The joint field along the rotations by a smooth angle. It has two bounded
slopes, uniformly in the scale. The first one is the drift of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator flow difference hasDerivAt_flow)
open Joint (Compact Test bondPoint bondWeight slope sampleNorm angle bondSum jointField currentField
  spinField drift)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint sampleConstant sampleConstant_pos)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {T : SpinSpace N →L[ℝ] SpinSpace N} {B : Generator N}

/-- A weighted sum of one component of the spins, turned `k` times by the generator. -/
def siteTotal (B : Generator N) (y : SpinSpace N) (k : ℕ) (S : Finset Site) (w : Site → ℝ)
    (σ : SpinConfiguration N) : ℝ := ∑ x ∈ S, w x * ⟪y, (B.op ^ k) (σ x).val⟫_ℝ

theorem hasSlope_siteTotal (B : Generator N) (y : SpinSpace N) (k : ℕ) (S : Finset Site)
    (w : Site → ℝ) (a : Site →₀ ℝ) : (rotation B a).HasSlope (siteTotal B y k S w)
      (siteTotal B y (k + 1) S fun x => w x * a x) := by
  have hc (k : ℕ) (w : Site → ℝ) : Continuous (siteTotal B y k S w) :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_const.inner
      ((B.op ^ k).continuous.comp (PhaseDiagram.continuous_spin N x)))
  refine ⟨hc _ _, hc _ _, fun t σ => ?_⟩
  refine (HasDerivAt.fun_sum fun x _ => ((HasDerivAt.inner ℝ (hasDerivAt_const t y)
    ((B.op ^ k).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flow B a t σ x))).const_mul
      (w x))).congr_deriv ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_zero_left, add_zero, map_smul, real_inner_smul_right, pow_succ]
  change _ = w x * a x * ⟪y, (B.op ^ k) (B.op (flow B a t σ x).val)⟫_ℝ
  ring

theorem abs_siteTotal_le (B : Generator N) (y : SpinSpace N) (k : ℕ) (S : Finset Site)
    (w : Site → ℝ) (σ : SpinConfiguration N) :
    |siteTotal B y k S w σ| ≤ ‖y‖ * ‖B.op ^ k‖ * ∑ x ∈ S, |w x| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))) (abs_nonneg _)
  simpa [show ‖(σ x).val‖ = 1 from norm_eq_of_mem_sphere _] using (B.op ^ k).le_opNorm (σ x).val

/-- The weights of a spin field times the angles have a bounded sum. -/
theorem sum_site_le {r : Scale} (hr : 1 ≤ r.val) (f : RealTest) (S : Finset Site) {A : Site → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ x, |A x| ≤ r.val ^ (-(1:ℝ)/2) * M) :
    ∑ x ∈ S, |r.val ^ (-(5:ℝ)/2) * f (samplePoint r x) * A x| ≤ sampleConstant * sampleNorm f * M := by
  have h1 := Joint.sum_abs_sample_le hr f S
  have h2 : ∑ x ∈ S, |r.val ^ (-(5:ℝ)/2) * f (samplePoint r x) * A x| ≤
      ∑ x ∈ S, (r.val⁻¹) ^ 3 * M * |f (samplePoint r x)| := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos r.property _), ← Joint.scale_spin]
    refine (mul_le_mul_of_nonneg_left (hA x) (mul_nonneg (Real.rpow_nonneg r.property.le _)
      (abs_nonneg _))).trans (le_of_eq (by ring))
  rw [← Finset.mul_sum] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg
    (inv_nonneg.mpr r.property.le) 3) hM)).trans (le_of_eq ?_))
  have h3 : (r.val⁻¹) ^ 3 * r.val ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ r.property.ne', one_pow]
  linear_combination M * sampleConstant * sampleNorm f * h3

theorem abs_angle_le (r : Scale) {b : RealTest} (hb : HasCompactSupport (⇑b)) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) (x : Site) : |angle r b hb x| ≤ r.val ^ (-(1:ℝ)/2) * M := by
  rw [Joint.angle_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos r.property _)]
  exact mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg r.property.le _)

/-- The joint field has two bounded slopes along the rotation by a smooth angle. -/
theorem exists_joint_slope (hT : T.adjoint = -T) (β : ℝ) (z y : SpinSpace N) {v : Test}
    (hv : Compact v) {b : RealTest} (hb : HasCompactSupport (⇑b)) :
    ∃ (K : ℝ) (D₂ : Scale → SpinConfiguration N → ℝ), ∀ᶠ r in atTop,
      IsSmooth (rotation (Ward.generator T hT) (angle r b hb)) (jointField β T z y r v)
        (drift β T y r b v) (D₂ r) K := by
  let B := Ward.generator T hT
  let u : Fin 3 → RealTest := fun i => v (some i)
  let f := v none
  choose Q hQ using fun r => Joint.exists_bonds (u := u) (fun i => hv (some i)) r
  choose S _ hS using fun r => Joint.exists_common_sites hv r
  let w (r : Scale) (p : LatticeBond) : ℝ := β * -bondWeight r u p
  let s (r : Scale) (x : Site) : ℝ := r.val ^ (-(5:ℝ)/2) * f (samplePoint r x)
  let A (r : Scale) := angle r b hb
  let D (r : Scale) (σ : SpinConfiguration N) : ℝ := bondTotal B 1 (Q r) (w r) σ + siteTotal B y 0 (S r) (s r) σ
  let D₁ (r : Scale) (σ : SpinConfiguration N) : ℝ := bondTotal B 2 (Q r) (next 1 (A r) (w r)) σ +
    siteTotal B y 1 (S r) (fun x => s r x * A r x) σ
  let D₂ (r : Scale) (σ : SpinConfiguration N) : ℝ :=
    bondTotal B 3 (Q r) (next 2 (A r) (next 1 (A r) (w r))) σ +
      siteTotal B y 2 (S r) (fun x => s r x * A r x * A r x) σ
  have hD (r : Scale) : (rotation B (A r)).HasSlope (D r) (D₁ r) :=
    (hasSlope_bondTotal (by norm_num) _ _).add (hasSlope_siteTotal B y 0 _ _ _)
  have hD₁ (r : Scale) : (rotation B (A r)).HasSlope (D₁ r) (D₂ r) :=
    (hasSlope_bondTotal (by norm_num) _ _).add (hasSlope_siteTotal B y 1 _ _ _)
  have he (r : Scale) (σ : SpinConfiguration N) : jointField β T z y r v σ =
      D r σ - ∑ x ∈ S r, s r x * ⟪y, z⟫_ℝ := by
    have h1 : currentField β T r u σ = bondTotal B 1 (Q r) (w r) σ := by
      rw [Joint.currentField_eq_sum (hQ r), bondTotal_one hT, bondSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [neg_mul, neg_neg]
      rfl
    have h2 : spinField z y r f σ =
        siteTotal B y 0 (S r) (s r) σ - ∑ x ∈ S r, s r x * ⟪y, z⟫_ℝ := by
      rw [Joint.spinField_eq_sum z y (hS r), siteTotal, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_sub_right, pow_zero]
      change _ = s r x * ⟪y, (σ x).val⟫_ℝ - _
      simp only [s]
      ring
    change currentField β T r u σ + spinField z y r f σ = _
    rw [h1, h2]
    simp only [D]
    ring
  have hdr (r : Scale) : drift β T y r b v = D₁ r := by
    funext σ
    have h1 := Joint.hasDerivAt_jointField (β := β) hT z y r b hb hv σ 0
    have h2 := ((hD r).deriv 0 σ).sub_const (∑ x ∈ S r, s r x * ⟪y, z⟫_ℝ)
    simp only [he] at h1
    have h3 := h1.unique h2
    rw [(rotation B (A r)).move_zero] at h3
    rw [show flow (Ward.generator T hT) (angle r b hb) 0 σ = σ from
      (rotation B (A r)).move_zero σ] at h3
    exact h3
  have hJ (r : Scale) : (rotation B (A r)).HasSlope (jointField β T z y r v) (D₁ r) :=
    ⟨Joint.continuous_jointField z y r v, (hD r).slope, fun t σ => by
      simp only [he]
      exact ((hD r).deriv t σ).sub_const _⟩
  obtain ⟨K, hK, hKt⟩ := eventually_tame b
  obtain ⟨M, hM0, hM⟩ := exists_bound_test hb
  let U := 17 * sampleConstant * ∑ i, sampleNorm (u i) ^ 2
  let F := sampleConstant * sampleNorm f
  have hF0 : 0 ≤ F := mul_nonneg sampleConstant_pos.le (apply_nonneg _ _)
  have hB := (bondBound_pos B).le
  let G := ‖y‖ * ‖B.op ^ 1‖ * (F * M) + ‖y‖ * ‖B.op ^ 2‖ * (F * M * M)
  refine ⟨bondBound B * (|β| * (U + K)) + G, D₂, ?_⟩
  filter_upwards [hKt K le_rfl, eventually_ge_atTop (⟨1, one_pos⟩ : Scale)] with r hr hr1
  have hr1' : 1 ≤ r.val := hr1
  have e1 : ∑ p ∈ Q r, |next 1 (A r) (w r) p| ≤ |β| * (U + K) := by
    have h2 : ∑ p ∈ Q r, |bondWeight r u p| * |bondWeight r (slope r b) p| ≤
        ∑ p ∈ Q r, (bondWeight r u p ^ 2 + bondWeight r (slope r b) p ^ 2) :=
      Finset.sum_le_sum fun e _ => by
        nlinarith [sq_nonneg (|bondWeight r u e| - |bondWeight r (slope r b) e|),
          sq_abs (bondWeight r u e), sq_abs (bondWeight r (slope r b) e),
          sq_nonneg (bondWeight r u e), sq_nonneg (bondWeight r (slope r b) e)]
    rw [Finset.sum_add_distrib] at h2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h2.trans (add_le_add
      (sum_sq_weight_le hr1' u (Q r)) (hr.square (Q r)))) (abs_nonneg β))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [abs_next, difference_angle, abs_neg, abs_mul, abs_neg, mul_assoc]
  have e2 : ∑ p ∈ Q r, |next 2 (A r) (next 1 (A r) (w r)) p| ≤ |β| * (U + K) := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans e1
    rw [abs_next, difference_angle, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) ((hr.single p).trans hr.small)
  have hA (x : Site) : |A r x| ≤ r.val ^ (-(1:ℝ)/2) * M := abs_angle_le r hb hM x
  have hA' (x : Site) : |A r x| ≤ M := (hA x).trans
    (mul_le_of_le_one_left hM0 (Real.rpow_le_one_of_one_le_of_nonpos hr1' (by norm_num)))
  have e3 : ∑ x ∈ S r, |s r x * A r x| ≤ F * M := sum_site_le hr1' f (S r) hM0 hA
  have e4 : ∑ x ∈ S r, |s r x * A r x * A r x| ≤ F * M * M := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans
      ((Finset.sum_mul _ _ M).symm.trans_le (mul_le_mul_of_nonneg_right e3 hM0))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA' x) (abs_nonneg _)
  have n1 : 0 ≤ ‖y‖ * ‖B.op ^ 1‖ * (F * M) := by positivity
  have n2 : 0 ≤ ‖y‖ * ‖B.op ^ 2‖ * (F * M * M) := by positivity
  rw [hdr]
  refine ⟨hJ r, hD₁ r, fun σ => (abs_add_le _ _).trans (add_le_add
    ((abs_bondTotal_le 2 _ _ σ).trans (mul_le_mul_of_nonneg_left e1 hB)) ?_),
    fun σ => (abs_add_le _ _).trans (add_le_add
      ((abs_bondTotal_le 3 _ _ σ).trans (mul_le_mul_of_nonneg_left e2 hB)) ?_)⟩
  · refine ((abs_siteTotal_le B y 1 _ _ σ).trans (mul_le_mul_of_nonneg_left e3 (by positivity))).trans ?_
    exact le_add_of_nonneg_right n2
  · refine ((abs_siteTotal_le B y 2 _ _ σ).trans (mul_le_mul_of_nonneg_left e4 (by positivity))).trans ?_
    exact le_add_of_nonneg_left n1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
