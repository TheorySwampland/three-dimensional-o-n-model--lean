module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Sphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The negative flux from narrow caps

The radial derivative of a cap has total mass minus one. As the cap
narrows, its integral reads the flux at the sphere itself. The flux is
then written as a ball integral of a function of the direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation MeasureTheory Filter
open OrderedPhase.Newton (Space Sphere angular ballIntegral)
open Current.Insertion (radialPart capSlope)
open Stress.Geometry
open scoped Topology ContDiff

variable {J : Fin 3 → Point 2 → ℝ} {c : Point 2} {r w m : ℝ}

private theorem profile_compact {θ : ℝ → ℝ} (hw : 0 ≤ w) (hr : 0 < r) (hθ : IsCap r w θ) :
    HasCompactSupport fun s : ℝ => θ (s ^ 2) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(r + w)) (b := r + w)) fun s hs => ?_
  by_contra h
  refine hs (hθ.outer _ ?_)
  have ha : r + w < |s| := by
    by_contra hn
    exact h (abs_le.mp (not_lt.mp hn))
  rw [← sq_abs s]
  exact pow_le_pow_left₀ (by linarith) ha.le 2

/-- If all narrow caps have the same integral, it is minus the flux. -/
theorem shellFlux_eq (hw : 0 < w) (hw' : w < r)
    (hJ : ∀ i, ContinuousOn (J i) (shellSet c r w))
    (hc : ∀ v, 0 < v → v ≤ w → ∀ θ, IsCap r v θ →
      (∫ p, ∑ i, capSlope θ i (p - c) * J i p) = m) :
    shellFlux J c r w r = -m := by
  have hr : 0 < r := hw.trans hw'
  let B := shellFlux J c r w
  have hB : Continuous B := shellFlux_continuous hw.le hw' hJ
  suffices h : |B r + m| ≤ 0 by
    have := abs_nonpos_iff.mp h
    change B r = -m
    linarith only [this]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hB r ε hε
  let v := min w (δ / 2)
  have hv : 0 < v := lt_min hw (half_pos hδ)
  have hvw : v ≤ w := min_le_left _ _
  obtain ⟨θ, hθ⟩ := exists_cap hr hv
  let η : ℝ → ℝ := fun s => θ (s ^ 2)
  have hη : ContDiff ℝ 1 η := (hθ.smooth.of_le (by simp)).comp (contDiff_id.pow 2)
  have hs := profile_compact hv.le hr hθ
  have hη' := hη.continuous_deriv le_rfl
  have hi : Integrable (deriv η) := hη'.integrable_of_hasCompactSupport hs.deriv
  have hiB : Integrable fun s => deriv η s * B s :=
    (hη'.mul hB).integrable_of_hasCompactSupport hs.deriv.mul_right
  have ht : (∫ s in Set.Ioi (0 : ℝ), deriv η s) = -1 := by
    rw [hs.integral_Ioi_deriv_eq hη]
    change -θ (0 ^ 2) = -1
    rw [hθ.inner _ (by rw [zero_pow two_ne_zero]; positivity)]
  have hm : (∫ s in Set.Ioi (0 : ℝ), deriv η s * B s) = m := by
    rw [← hc v hv hvw θ hθ, cap_polar hv.le hvw hw' hJ hθ]
  have he : B r + m = ∫ s in Set.Ioi (0 : ℝ), deriv η s * (B s - B r) := by
    simp only [mul_sub]
    rw [integral_sub hiB.integrableOn (hi.mul_const (B r)).integrableOn, integral_mul_const,
      ht, hm]
    ring
  have hn : ∀ s ∈ Set.Ioi (0 : ℝ), ‖deriv η s * (B s - B r)‖ ≤ ε * -deriv η s := by
    intro s h₀
    have h₀' : 0 < s := h₀
    have hdη : deriv η s = deriv θ (s ^ 2) * (2 * s) := by
      have h := ((hθ.smooth.differentiable (by simp) (s ^ 2)).hasDerivAt.comp s
        (hasDerivAt_pow 2 s)).deriv
      refine Eq.trans h ?_
      norm_num
    by_cases h : |s - r| ≤ v
    · have hle : deriv η s ≤ 0 := by
        rw [hdη]
        exact mul_nonpos_of_nonpos_of_nonneg hθ.antitone.deriv_nonpos (by positivity)
      have hdist : dist s r < δ := by
        rw [Real.dist_eq]
        exact (h.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
      have hb := (hd s hdist).le
      rw [Real.dist_eq] at hb
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hle, mul_comm ε]
      exact mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hle)
    · rw [hdη, hθ.deriv_zero hv.le (hvw.trans_lt hw') h₀' (not_le.mp h)]
      simp
  have hf := norm_integral_le_of_norm_le (hi.neg.const_mul ε).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hn))
  rw [← he, integral_const_mul] at hf
  simp only [Pi.neg_apply] at hf
  rw [integral_neg, ht, neg_neg, mul_one] at hf
  exact hf

private theorem sphere_compact : IsCompact {q : Point 2 | radius q = 1} := by
  refine (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset
    (isClosed_eq continuous_radius continuous_const) fun q hq => ?_
  rw [mem_closedBall_zero_iff]
  exact (Current.Insertion.radius_ge q).trans (le_of_eq hq)

/-- The flux as a function of the direction only, averaged over the ball. -/
theorem ball_flux (hw : 0 < w) (hw' : w < r)
    (hJ : ∀ i, ContinuousOn (J i) (shellSet c r w)) :
    let density := fun y : Point 2 =>
      ∑ i, ((radius y)⁻¹ • y) i * J i (c + r • ((radius y)⁻¹ • y))
    IntegrableOn density {y | radius y < r} ∧
      -(3 / r) * (∫ y in {y | radius y < r}, density y) = -shellFlux J c r w r := by
  have hr : 0 < r := hw.trans hw'
  let g : Point 2 → ℝ := fun N => ∑ i, N i * J i (c + r • N)
  let D : Point 2 → ℝ := fun y => g ((radius y)⁻¹ • y)
  have hg : ContinuousOn g {q | radius q = 1} := by
    refine continuousOn_finsetSum _ fun i _ => (continuous_apply i).continuousOn.mul
      ((hJ i).comp (by fun_prop) fun q hq => ?_)
    change |radius (c + r • q - c) - r| ≤ w
    rw [add_sub_cancel_left, radius_smul hr.le, show radius q = 1 from hq, mul_one, sub_self,
      abs_zero]
    exact hw.le
  have hN (y : Point 2) (hy : y ≠ 0) : radius ((radius y)⁻¹ • y) = 1 := by
    have h := radius_pos hy
    rw [radius_smul (inv_pos.mpr h).le, inv_mul_cancel₀ h.ne']
  have hcD : ContinuousOn D {0}ᶜ := by
    refine hg.comp (((continuous_radius.continuousOn).inv₀ fun y hy =>
      (radius_pos hy).ne').smul continuousOn_id) fun y hy => hN y hy
  obtain ⟨C, hC⟩ := sphere_compact.exists_bound_of_continuousOn hg
  have hae : ∀ᵐ y : Point 2, y ≠ 0 := Measure.ae_ne volume 0
  have hmeas : AEStronglyMeasurable D volume := by
    have h := hcD.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
  have hset : WithLp.ofLp ⁻¹' {y : Point 2 | radius y < r} = Metric.ball (0 : Space) r := by
    ext q
    rw [Set.mem_preimage, Set.mem_ofPred_eq, flat_radius, mem_ball_zero_iff]
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hfin : volume {y : Point 2 | radius y < r} ≠ ⊤ := by
    refine ((measure_mono fun y hy => ?_).trans_lt
      (isCompact_closedBall (0 : Point 2) r).measure_lt_top).ne
    rw [mem_closedBall_zero_iff]
    exact (Current.Insertion.radius_ge y).trans (le_of_lt hy)
  have hi : IntegrableOn D {y | radius y < r} :=
    Measure.integrableOn_of_bounded hfin hmeas (M := C)
      (ae_restrict_of_ae (hae.mono fun y hy => hC _ (hN y hy)))
  refine ⟨hi, ?_⟩
  let u : Space → ℝ := fun q => D q.ofLp
  have hu : IntegrableOn u (Metric.ball 0 r) := by
    have h := (hm.integrableOn_comp_preimage flat (f := D)).mpr hi
    rwa [hset] at h
  have hb : (∫ y in {y : Point 2 | radius y < r}, D y) = ballIntegral u r := by
    have h := hm.setIntegral_preimage_emb flat D {y : Point 2 | radius y < r}
    rw [hset] at h
    exact h.symm
  have ha (t : ℝ) (ht : 0 < t) : angular u t = r⁻¹ * angular (radialPart J c) r := by
    rw [angular, angular, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have hv : (radius (t • (v : Space)).ofLp)⁻¹ • (t • (v : Space)).ofLp = (v : Space).ofLp := by
      rw [radius_ray v ht, WithLp.ofLp_smul, inv_smul_smul₀ ht.ne']
    change (∑ i, ((radius (t • (v : Space)).ofLp)⁻¹ • (t • (v : Space)).ofLp) i *
      J i (c + r • ((radius (t • (v : Space)).ofLp)⁻¹ • (t • (v : Space)).ofLp))) =
      r⁻¹ * ∑ i, (r * (v : Space).ofLp i) * J i (c + r • (v : Space).ofLp)
    rw [hv, Finset.mul_sum]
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
  rw [hb, hp, shellFlux, clamp_eq (by rw [sub_self, abs_zero]; exact hw.le)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
