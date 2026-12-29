module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row.Image

/-! # Weak limits of whole-plane readings in a fixed lattice row -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Light.Plane

variable (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (X : Ultra.operators Wave.Layer)

private def rowCompress (q : ℕ × ℕ) : Whole ν →L[ℂ] Whole ν :=
  let R := restrict ν (i, q)
  R.adjoint.comp ((X.val (i, q)).comp R)

private theorem rowCompress_bound (q : ℕ × ℕ) : ‖rowCompress ν i X q‖ ≤ ‖X.val (i, q)‖ := by
  let R := restrict ν (i, q)
  let T := X.val (i, q)
  have hR : ‖R‖ ≤ 1 := restrict_bound ν (i, q)
  have hR' : ‖R.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map R).trans_le hR
  calc
    _ ≤ ‖R.adjoint‖ * ‖T.comp R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T.comp R‖ := mul_le_of_le_one_left (norm_nonneg (T.comp R)) hR'
    _ ≤ ‖T‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg T) hR

/-- Return the finite reading on each fiber to the whole plane and take
the weak operator limit along the inner ultrafilter. -/
def rowWeak : Whole ν →L[ℂ] Whole ν :=
  weak W (rowCompress ν i X) fun q =>
    (rowCompress_bound ν i X q).trans (X.property.choose_spec (i, q))

theorem rowWeak_inner (x y : Whole ν) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict ν (i, q) x, X.val (i, q) (restrict ν (i, q) y)⟫_ℂ)
      W (𝓝 ⟪x, rowWeak ν W i X y⟫_ℂ) := by
  unfold rowWeak
  refine (weak_inner W (rowCompress ν i X) _ x y).congr fun q => ?_
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem rowWeak_norm {K : ℝ} (h : ∀ᶠ q : ℕ × ℕ in W, ‖X.val (i, q)‖ ≤ K) :
    ‖rowWeak ν W i X‖ ≤ K := by
  unfold rowWeak
  exact weak_norm_of_eventually W _ _ (h.mono fun q hq => (rowCompress_bound ν i X q).trans hq)

theorem rowImage_limit {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (W : Ultrafilter (ℕ × ℕ)) (i : ℕ) (X : Ultra.operators Wave.Layer) (x : Whole ν)
    {z : Whole ν} (hz : Tendsto (Plane.rowImage hν X i x) W (𝓝 z)) :
    z = Plane.step hν (rowWeak ν W i X x) := by
  apply ext_inner_left ℂ
  intro y
  have hrow (q : ℕ × ℕ) : ⟪y, Plane.rowImage hν X i x q⟫_ℂ =
      ⟪restrict ν (i, q) (step hν y), X.val (i, q) (restrict ν (i, q) x)⟫_ℂ := by
    rw [Plane.rowImage, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (step_positive hν).isSelfAdjoint, ContinuousLinearMap.adjoint_inner_right]
  have hlim := (rowWeak_inner ν W i X (step hν y) x).congr fun q => (hrow q).symm
  have he := tendsto_nhds_unique ((tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) hz) hlim
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (step_positive hν).isSelfAdjoint]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
