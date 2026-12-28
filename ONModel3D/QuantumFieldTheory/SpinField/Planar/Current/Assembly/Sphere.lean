module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Cap
public import ONModel3D.QuantumFieldTheory.Infrastructure.Theory.Symmetry.NoetherCurrent
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reading a flux from the gradients of radial functions

Let a continuous vector field pair with the gradient of every decreasing
radial cap of width around r in the same way. The average over the
sphere of radius r is then that value. The ball integral in the Ward
identity is a multiple of this average.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical QFTInfra.Foundation MeasureTheory Filter Set
open OrderedPhase.Newton (Space Sphere angular ballIntegral)
open Insertion (radialPart capSlope capSlope_continuous capSlope_compact)
open scoped Topology ContDiff

variable {J : Fin 3 → Point 2 → ℝ} {c : Point 2} {r s Q δ : ℝ}

private theorem flat : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding

private theorem flat_radius (q : Space) : radius q.ofLp = ‖q‖ := by
  simp [radius, EuclideanSpace.norm_eq]

private theorem radius_ray (w : Sphere) {t : ℝ} (ht : 0 < t) :
    radius (t • (w : Space)).ofLp = t := by
  rw [flat_radius, norm_smul, OrderedPhase.Newton.norm_coe, mul_one, Real.norm_of_nonneg ht.le]

/-- A smooth decreasing profile of the squared radius, one up to p and zero from q. -/
def profile (p q t : ℝ) : ℝ := Real.smoothTransition ((q - t) / (q - p))

theorem profile_smooth (p q : ℝ) : ContDiff ℝ ∞ (profile p q) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem profile_one {p q t : ℝ} (h : p < q) (ht : t ≤ p) : profile p q t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

theorem profile_zero {p q t : ℝ} (h : p < q) (ht : q ≤ t) : profile p q t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

theorem profile_antitone {p q : ℝ} (h : p < q) : Antitone (profile p q) := fun _ _ ht =>
  Real.smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (sub_pos.mpr h)).mpr (by linarith))

theorem radialPart_continuous (hJ : ∀ i, Continuous (J i)) (c : Point 2) :
    Continuous (radialPart J c) := by
  have hf : Continuous fun q : Space => q.ofLp := PiLp.continuous_ofLp 2 _
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).mul
    ((hJ i).comp (continuous_const.add hf))

/-- Radial integration of a cap against a continuous field. -/
theorem cap_integral (hJ : ∀ i, Continuous (J i)) (c : Point 2) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) :
    (∫ p, ∑ i, capSlope θ i (p - c) * J i p) =
      ∫ s in Ioi (0 : ℝ), deriv θ (s ^ 2) * (2 * s) * (s * angular (radialPart J c) s) := by
  let F : Point 2 → ℝ := fun p => ∑ i, capSlope θ i (p - c) * J i p
  have hc (i : Fin 3) : HasCompactSupport fun p => capSlope θ i (p - c) :=
    (capSlope_compact hT i).comp_homeomorph (Homeomorph.subRight c)
  have hF : Integrable F := integrable_finsetSum _ fun i _ =>
    (((capSlope_continuous hθ i).comp (continuous_id.sub continuous_const)).mul
      (hJ i)).integrable_of_hasCompactSupport (hc i).mul_right
  let U : Space → ℝ := fun q => F (c + q.ofLp)
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hU : Integrable U :=
    (hm.integrable_comp_emb flat (g := fun y => F (c + y))).mpr (hF.comp_add_left c)
  have hs : (∫ p, F p) = ∫ q, U q := by
    rw [← integral_add_left_eq_self F c]
    exact (hm.integral_comp flat fun y => F (c + y)).symm
  change (∫ p, F p) = _
  rw [hs, OrderedPhase.Newton.integral_polar U hU]
  refine setIntegral_congr_fun measurableSet_Ioi fun s h₀ => ?_
  have he : angular U s = 2 * deriv θ (s ^ 2) * angular (radialPart J c) s := by
    rw [angular, angular, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change (∑ i, capSlope θ i (c + (s • (w : Space)).ofLp - c) *
      J i (c + (s • (w : Space)).ofLp)) = 2 * deriv θ (s ^ 2) *
        ∑ i, (s • (w : Space)).ofLp i * J i (c + (s • (w : Space)).ofLp)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel_left, capSlope, radius_ray w h₀]
    ring
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
