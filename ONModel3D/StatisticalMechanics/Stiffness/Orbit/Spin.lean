module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Site

/-! A spin field has two slopes along the rotation by a smooth angle. The second one tends
to zero uniformly. -/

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

/-- A spin field has a small second slope along the rotation by a smooth angle. -/
theorem exists_spin_slope (hT : T.adjoint = -T) (β : ℝ) (z y : SpinSpace N) {f b : RealTest}
    (hf : HasCompactSupport (⇑f)) (hb : HasCompactSupport (⇑b)) :
    ∃ D₂ : Scale → SpinConfiguration N → ℝ, ∀ᶠ r in atTop,
      (rotation (Ward.generator T hT) (angle r b hb)).HasSlope (jointField β T z y r (Joint.spin f))
        (drift β T y r b (Joint.spin f)) ∧
      (rotation (Ward.generator T hT) (angle r b hb)).HasSlope (drift β T y r b (Joint.spin f)) (D₂ r) ∧
      ∀ σ, |D₂ r σ| ≤ 1 := by
  let B := Ward.generator T hT
  have hv : Compact (Joint.spin f) := fun i => by
    cases i with
    | none => simpa using hf
    | some i =>
      rw [Joint.spin_some]
      exact HasCompactSupport.zero
  choose S _ hS using fun r => Joint.exists_common_sites hv r
  simp only [Joint.spin_none] at hS
  let s (r : Scale) (x : Site) : ℝ := r.val ^ (-(5:ℝ)/2) * f (samplePoint r x)
  let A (r : Scale) := angle r b hb
  let D₁ (r : Scale) : SpinConfiguration N → ℝ := siteTotal B y 1 (S r) fun x => s r x * A r x
  let D₂ (r : Scale) : SpinConfiguration N → ℝ := siteTotal B y 2 (S r) fun x => s r x * A r x * A r x
  have he (r : Scale) (σ : SpinConfiguration N) : jointField β T z y r (Joint.spin f) σ =
      siteTotal B y 0 (S r) (s r) σ - ∑ x ∈ S r, s r x * ⟪y, z⟫_ℝ := by
    have h0 : currentField β T r (fun i => Joint.spin f (some i)) σ = 0 := by
      have h := (Joint.currentLinear β T r σ).map_zero
      rw [Joint.currentLinear_apply] at h
      rw [← h]
      refine congrArg (fun w => currentField β T r w σ) (funext fun i => ?_)
      rw [Joint.spin_some]
      rfl
    change currentField β T r _ σ + spinField z y r (Joint.spin f none) σ = _
    rw [h0, zero_add, Joint.spin_none, Joint.spinField_eq_sum z y (hS r), siteTotal,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sub_right, pow_zero]
    change _ = s r x * ⟪y, (σ x).val⟫_ℝ - _
    simp only [s]
    ring
  have hD (r : Scale) := hasSlope_siteTotal B y 0 (S r) (s r) (A r)
  have hdr (r : Scale) : drift β T y r b (Joint.spin f) = D₁ r := by
    funext σ
    have h1 := Joint.hasDerivAt_jointField (β := β) hT z y r b hb hv σ 0
    have h2 := ((hD r).deriv 0 σ).sub_const (∑ x ∈ S r, s r x * ⟪y, z⟫_ℝ)
    simp only [he] at h1
    have h3 := h1.unique h2
    rw [(rotation B (A r)).move_zero] at h3
    rw [show flow (Ward.generator T hT) (angle r b hb) 0 σ = σ from
      (rotation B (A r)).move_zero σ] at h3
    exact h3
  obtain ⟨M, hM0, hM⟩ := exists_bound_test hb
  let F := sampleConstant * sampleNorm f
  have ht : Tendsto (fun r : Scale => ‖y‖ * ‖B.op ^ 2‖ * (F * M * (r.val ^ (-(1:ℝ)/2) * M))) atTop
      (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      (tendsto_Ioi_atTop.mp (tendsto_id (α := Scale) (x := atTop)))
    have h1 := ((h.mul_const M).const_mul (F * M)).const_mul (‖y‖ * ‖B.op ^ 2‖)
    simp only [zero_mul, mul_zero] at h1
    refine h1.congr fun r => ?_
    simp only [Function.comp_apply, id, neg_div]
  refine ⟨D₂, ?_⟩
  filter_upwards [ht.eventually (eventually_le_nhds one_pos),
    eventually_ge_atTop (⟨1, one_pos⟩ : Scale)] with r h1 h2
  have hA (x : Site) : |A r x| ≤ r.val ^ (-(1:ℝ)/2) * M := abs_angle_le r hb hM x
  have h0 : 0 ≤ r.val ^ (-(1:ℝ)/2) * M := (abs_nonneg _).trans (hA 0)
  rw [hdr]
  refine ⟨⟨Joint.continuous_jointField z y r _, (hD r).slope, fun t σ => ?_⟩,
    hasSlope_siteTotal B y 1 _ _ _, fun σ => ?_⟩
  · simp only [he]
    exact ((hD r).deriv t σ).sub_const _
  · refine ((abs_siteTotal_le B y 2 _ _ σ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans h1
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (sum_site_le h2 f (S r) hM0 hA) h0))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
