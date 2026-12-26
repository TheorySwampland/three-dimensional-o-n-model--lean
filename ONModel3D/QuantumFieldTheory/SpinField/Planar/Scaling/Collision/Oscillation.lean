module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Spread

/-! Oscillation away from collisions. The reflected displacement bound
applies at a fixed fraction of the box radius. In physical coordinates
the change is controlled by the total displacement of both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics.PhaseDiagram.Decay.Flat (spread density)

/-- The same two neighborhoods work on every sufficiently fine mesh,
for arbitrary choices of the sites in both neighborhoods. -/
theorem Regular.oscillation {ν : State} {z : UnitFn} {Δ : ℝ} (h : Regular ν z Δ)
    (x y : Point 2) (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ u v u' v' : Site,
      dist (latticePoint a.val u) x ≤ δ → dist (latticePoint a.val v) y ≤ δ →
      dist (latticePoint a.val u') x ≤ δ → dist (latticePoint a.val v') y ≤ δ →
      |(z a).val ^ 2 * twoPoint ν (u-v) - (z a).val ^ 2 * twoPoint ν (u'-v')| ≤ ε := by
  let r := min 1 (dist x y / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos (dist_pos.mpr hxy))
  have hry : r ≤ dist x y / 2 := min_le_right _ _
  obtain ⟨K,hK,hspread⟩ := spread (Mesh.input_of_free h.free) hr (min_le_left _ _)
  obtain ⟨C,hC,hbound⟩ := h.bound
  let δ := min (r / 160) (ε / (K * 8 * C))
  have hδ : δ ≤ r / 160 := min_le_left _ _
  have hcost : K * 8 * C * δ ≤ ε :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨δ, by positivity, ?_⟩
  filter_upwards [hbound, tendsto_spacing_zero.eventually_le_const zero_lt_one,
    tendsto_spacing_zero.eventually_le_const (show 0 < r / 32 by positivity)]
    with a hb ha ha' u v u' v' hu hv hu' hv'
  have hm : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have h16 : 16 ≤ r * (meshRadius a : ℝ) := by
    rw [← div_le_iff₀ hm, div_eq_mul_inv]
    linarith only [inv_meshRadius_le a, ha']
  have hfar : r * (meshRadius a : ℝ) ≤ dist (u'-v') 0 := by
    rw [dist_zero_right, ← dist_eq_norm, ← mul_le_mul_iff_right₀ a.property,
      ← dist_sample_site, mul_left_comm, mul_comm a.val]
    refine (mul_le_of_le_one_right hr.le (meshRadius_mul_le_one ha)).trans ?_
    have htri := dist_triangle4 x (latticePoint a.val u') (latticePoint a.val v') y
    rw [dist_comm] at hu'
    linarith only [htri, hu', hv', hδ, hry, hr]
  let w := u - v - (u' - v')
  have hw : a.val * dist w 0 ≤ 4 * δ := by
    rw [dist_zero_right, show w = (u - u') - (v - v') by unfold w; abel]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) a.property.le).trans ?_
    rw [mul_add, ← dist_eq_norm, ← dist_eq_norm, ← dist_sample_site, ← dist_sample_site]
    linarith only [hu, hu', hv, hv', dist_triangle_right (latticePoint a.val u)
      (latticePoint a.val u') x, dist_triangle_right (latticePoint a.val v)
      (latticePoint a.val v') y]
  have hrel : dist w 0 / (meshRadius a : ℝ) ≤ 8 * δ := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (inv_meshRadius_le a) dist_nonneg).trans ?_
    linarith only [hw]
  have hnear : 20 * dist w 0 ≤ r * (meshRadius a : ℝ) := by
    rw [← div_le_iff₀ hm, mul_div_assoc]
    linarith only [hrel,hδ]
  have hdiff := hspread _ h16 _ _ hfar hnear
  dsimp only [w] at hdiff
  rw [add_sub_cancel] at hdiff
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hdiff (sq_nonneg (z a).val)).trans ?_
  calc
    _ = K * (dist w 0 / (meshRadius a : ℝ)) * ((z a).val ^ 2 * density ν (meshRadius a)) := by
      dsimp only [w]
      ring
    _ ≤ K * (dist w 0 / (meshRadius a : ℝ)) * C :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ K * (8 * δ) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrel hK.le) hC.le
    _ = K * 8 * C * δ := by ring
    _ ≤ ε := hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
