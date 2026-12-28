module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Smear

/-! The narrow radial averages separate points. The translated defect is
continuous, so all of its averages being zero makes it vanish at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory Filter
open Stress.Geometry
open scoped Topology ContDiff

variable {m : ℕ} {J : Fin 3 → Point 2 → ℝ} {x : Config 2 m} {δ : Fin m → ℝ}

/-- A smooth profile equal to one below ρ² and to zero above 2ρ². -/
def bump (ρ t : ℝ) : ℝ := Real.smoothTransition (2 - t / ρ ^ 2)

theorem bump_smooth (ρ : ℝ) : ContDiff ℝ 1 (bump ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

theorem bump_zero {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (ht : 2 * ρ ^ 2 ≤ t) : bump ρ t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, le_div_iff₀ (pow_pos hρ 2)]
  exact ht

theorem bump_nonneg (ρ t : ℝ) : 0 ≤ bump ρ t := Real.smoothTransition.nonneg _

theorem bump_one (ρ : ℝ) : bump ρ 0 = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  norm_num

theorem defect_continuous (hJ : HasSphereFlux J x δ) {ξ : Point 2 → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) : Continuous (defect J x δ ξ) := by
  have h (i : Fin 3) : Continuous fun u => ∫ p, slope ξ i (p - u) * J i p := by
    have hn : HasCompactSupport fun t => slope ξ i (-t) :=
      (slope_compact hc i).comp_homeomorph (Homeomorph.neg (Point 2))
    have hs := hn.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      (hJ.integrable i) ((slope_continuous hξ i).comp continuous_neg)
    refine hs.congr fun u => ?_
    refine integral_congr_ae (.of_forall fun p => ?_)
    change J i p * slope ξ i (-(u - p)) = _
    rw [neg_sub, mul_comm]
  have hx := hξ.continuous
  unfold defect
  exact (continuous_finsetSum _ fun i _ => h i).sub (by fun_prop)

/-- The fluxes through all regular spheres give the integrated divergence
against every compactly supported angle. -/
theorem angle_flux (hJ : HasSphereFlux J x δ) {ξ : Point 2 → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) :
    (∑ i, ∫ p, slope ξ i p * J i p) = ∑ k, δ k * ξ (x k) := by
  let D := defect J x δ ξ
  have hD : Continuous D := defect_continuous hJ hξ hc
  suffices h : D 0 = 0 by
    have he : D 0 = (∑ i, ∫ p, slope ξ i p * J i p) - ∑ k, δ k * ξ (x k) := by
      simp only [D, defect, sub_zero]
    exact sub_eq_zero.mp (he.symm.trans h)
  by_contra hn
  have ha : 0 < |D 0| := abs_pos.mpr hn
  obtain ⟨r, hr, hd⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := 0)) _ (half_pos ha)
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let ψ : Point 2 → ℝ := cap (bump ρ)
  have hψ : Continuous ψ := (cap_smooth (bump_smooth ρ)).continuous
  have hψc : HasCompactSupport ψ := cap_compact (bump_zero hρ)
  have hψ₀ (u : Point 2) : 0 ≤ ψ u := bump_nonneg _ _
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψc
  have hpos : 0 < ∫ u, ψ u := by
    refine hψ.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψc hψ₀ (x := 0) ?_
    have h0 : radius (0 : Point 2) = 0 := by simp [radius]
    simp [ψ, cap, h0, bump_one]
  have hi : Integrable fun u => ψ u * D u :=
    (hψ.mul hD).integrable_of_hasCompactSupport hψc.mul_right
  have hz : (∫ u, ψ u * D u) = 0 :=
    defect_average hJ (bump_smooth ρ) (bump_zero hρ) hξ hc
  have hb (u : Point 2) : ‖ψ u * D 0 - ψ u * D u‖ ≤ |D 0| / 2 * ψ u := by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hψ₀ u), mul_comm]
    by_cases hu : 2 * ρ ^ 2 ≤ radius u ^ 2
    · have h : ψ u = 0 := bump_zero hρ _ hu
      rw [h, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (hψ₀ u)
      have hm : dist u 0 < r := by
        rw [dist_zero_right]
        refine (radius_ge u).trans_lt (lt_of_pow_lt_pow_left₀ 2 hr.le ?_)
        have h := not_le.mp hu
        simp only [ρ] at h
        nlinarith [sq_pos_of_pos hr]
      have h := (hd hm).le
      rwa [dist_comm, dist_eq_norm] at h
  have h := norm_integral_le_of_norm_le (hψi.const_mul (|D 0| / 2)) (.of_forall hb)
  rw [integral_sub (hψi.mul_const _) hi, hz, sub_zero, integral_mul_const, integral_const_mul,
    norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs] at h
  nlinarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
