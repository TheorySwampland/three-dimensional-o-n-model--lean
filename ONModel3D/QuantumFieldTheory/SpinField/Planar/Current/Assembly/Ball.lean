module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Average

/-!
# The radially projected field in a ball

The Ward identity integrates over a ball the outward component of the
field at the projected point of the sphere. This integral converges and
is a third of the radius times the average over the sphere.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical QFTInfra.Foundation MeasureTheory Filter Set
open OrderedPhase.Newton (Space Sphere angular ballIntegral)
open Insertion (radialPart radius_ge)
open Stress.Geometry (continuous_radius)
open scoped Topology

variable {J : Fin 3 → Point 2 → ℝ} {c : Point 2} {r : ℝ}

private theorem flat : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding

private theorem flat_radius (q : Space) : radius q.ofLp = ‖q‖ := by
  simp [radius, EuclideanSpace.norm_eq]

private theorem radius_ray (w : Sphere) {t : ℝ} (ht : 0 < t) :
    radius (t • (w : Space)).ofLp = t := by
  rw [flat_radius, norm_smul, OrderedPhase.Newton.norm_coe, mul_one, Real.norm_of_nonneg ht.le]

/-- The outward component of the field at the projection to the sphere. -/
def projected (J : Fin 3 → Point 2 → ℝ) (c : Point 2) (r : ℝ) (y : Point 2) : ℝ :=
  ∑ i, ((radius y)⁻¹ • y) i * J i (c + r • ((radius y)⁻¹ • y))

theorem unit_norm (y : Point 2) : ‖(radius y)⁻¹ • y‖ ≤ 1 := by
  have h : 0 ≤ radius y := Real.sqrt_nonneg _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h), inv_mul_eq_div]
  exact div_le_one_of_le₀ (radius_ge y) h

theorem projected_integrable (hJ : ∀ i, Continuous (J i)) (c : Point 2) (r : ℝ) :
    IntegrableOn (projected J c r) {y : Point 2 | radius y < r} := by
  have hu : Measurable fun y : Point 2 => (radius y)⁻¹ • y :=
    (continuous_radius.measurable.inv).smul measurable_id
  have hm : Measurable (projected J c r) := Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hu).mul
      ((hJ i).measurable.comp (measurable_const.add (hu.const_smul r)))
  have hb (i : Fin 3) : ∃ C : ℝ, ∀ N : Point 2, ‖N‖ ≤ 1 → |J i (c + r • N)| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point 2) 1).exists_bound_of_continuousOn
      ((hJ i).comp (continuous_const.add (continuous_const_smul r))).continuousOn
    exact ⟨C, fun N hN => hC N (mem_closedBall_zero_iff.mpr hN)⟩
  choose C hC using hb
  have hv : volume {y : Point 2 | radius y < r} ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : Point 2)) (r := r)).ne
      (measure_mono fun y hy => mem_ball_zero_iff.mpr ((radius_ge y).trans_lt hy))
  refine Measure.integrableOn_of_bounded (M := ∑ i, C i) hv hm.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, projected]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have h₁ : |((radius y)⁻¹ • y) i| ≤ 1 := (norm_le_pi_norm _ i).trans (unit_norm y)
  exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (hC i _ (unit_norm y))

theorem projected_integral (hJ : ∀ i, Continuous (J i)) (c : Point 2) (hr : 0 < r) :
    -(3 / r) * (∫ y in {y : Point 2 | radius y < r}, projected J c r y) =
      -(r * angular (radialPart J c) r) := by
  let D := projected J c r
  let u : Space → ℝ := fun q => D q.ofLp
  have hset : WithLp.ofLp ⁻¹' {y : Point 2 | radius y < r} = Metric.ball (0 : Space) r := by
    ext q
    rw [Set.mem_preimage, Set.mem_ofPred_eq, flat_radius, mem_ball_zero_iff]
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hu : IntegrableOn u (Metric.ball 0 r) := by
    have h := (hm.integrableOn_comp_preimage flat (f := D)).mpr (projected_integrable hJ c r)
    rwa [hset] at h
  have hb : (∫ y in {y : Point 2 | radius y < r}, D y) = ballIntegral u r := by
    have h := hm.setIntegral_preimage_emb flat D {y : Point 2 | radius y < r}
    rw [hset] at h
    exact h.symm
  have ha (t : ℝ) (ht : 0 < t) : angular u t = r⁻¹ * angular (radialPart J c) r := by
    rw [angular, angular, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hN : (radius (t • (w : Space)).ofLp)⁻¹ • (t • (w : Space)).ofLp =
        (w : Space).ofLp := by
      rw [radius_ray w ht, WithLp.ofLp_smul, inv_smul_smul₀ ht.ne']
    change (∑ i, ((radius (t • (w : Space)).ofLp)⁻¹ • (t • (w : Space)).ofLp) i *
      J i (c + r • ((radius (t • (w : Space)).ofLp)⁻¹ • (t • (w : Space)).ofLp))) =
      r⁻¹ * ∑ i, (r * (w : Space).ofLp i) * J i (c + r • (w : Space).ofLp)
    rw [hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, inv_mul_cancel_left₀ hr.ne']
  have hp : ballIntegral u r = r ^ 3 / 3 * (r⁻¹ * angular (radialPart J c) r) := by
    rw [OrderedPhase.Newton.polar_ball u hr hu]
    have hc : (∫ t in (0 : ℝ)..r, t ^ 2 * angular u t) =
        ∫ t in (0 : ℝ)..r, t ^ 2 * (r⁻¹ * angular (radialPart J c) r) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hr.le] at ht
      rw [ha t ht.1]
    rw [hc, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  change -(3 / r) * (∫ y in {y : Point 2 | radius y < r}, D y) = _
  rw [hb, hp]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
