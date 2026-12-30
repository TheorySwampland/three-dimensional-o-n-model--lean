module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak

/-! Weak row limits of the finite compressions. Their positive
transfers agree with any strong limit on the same row. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge (weak weak_inner weak_norm_of_eventually)

variable (β : Band) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (X : Ultra.operators Wave.Layer)

private def rowCompress (q : ℕ × ℕ) : Whole β →L[ℂ] Whole β :=
  let R := restrict β (i, q)
  R.adjoint.comp ((X.val (i, q)).comp R)

private theorem rowCompress_bound (q : ℕ × ℕ) : ‖rowCompress β i X q‖ ≤ ‖X.val (i, q)‖ := by
  let R := restrict β (i, q)
  let T := X.val (i, q)
  have hR : ‖R‖ ≤ 1 := restrict_bound β (i, q)
  have hR' : ‖R.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map R).trans_le hR
  calc
    _ ≤ ‖R.adjoint‖ * ‖T.comp R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T.comp R‖ := mul_le_of_le_one_left (norm_nonneg (T.comp R)) hR'
    _ ≤ ‖T‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg T) hR

/-- Return the finite reading on each fiber to the whole plane and take
the weak operator limit along the inner ultrafilter. -/
def rowWeak : Whole β →L[ℂ] Whole β :=
  weak W (rowCompress β i X) fun q =>
    (rowCompress_bound β i X q).trans (X.property.choose_spec (i, q))

theorem rowWeak_inner (x y : Whole β) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x, X.val (i, q) (restrict β (i, q) y)⟫_ℂ)
      W (𝓝 ⟪x, rowWeak β W i X y⟫_ℂ) := by
  unfold rowWeak
  refine (weak_inner W (rowCompress β i X) _ x y).congr fun q => ?_
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem rowWeak_norm {K : ℝ} (h : ∀ᶠ q : ℕ × ℕ in W, ‖X.val (i, q)‖ ≤ K) :
    ‖rowWeak β W i X‖ ≤ K := by
  unfold rowWeak
  exact weak_norm_of_eventually W _ _ (h.mono fun q hq => (rowCompress_bound β i X q).trans hq)

theorem rowImage_limit
    (W : Ultrafilter (ℕ × ℕ)) (i : ℕ) (X : Ultra.operators Wave.Layer) (x : Whole β)
    {z : Whole β} (hz : Tendsto (rowImage β X i x) W (𝓝 z)) :
    z = step β (rowWeak β W i X x) := by
  apply ext_inner_left ℂ
  intro y
  have hrow (q : ℕ × ℕ) : ⟪y, rowImage β X i x q⟫_ℂ =
      ⟪restrict β (i, q) (step β y), X.val (i, q) (restrict β (i, q) x)⟫_ℂ := by
    rw [rowImage, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (step_positive β).isSelfAdjoint, ContinuousLinearMap.adjoint_inner_right]
  have hlim := (rowWeak_inner β W i X (step β y) x).congr fun q => (hrow q).symm
  have he := tendsto_nhds_unique ((tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) hz) hlim
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (step_positive β).isSelfAdjoint]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
