module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Hessian
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic

/-! A compactly supported smooth interpolant of the lattice potential.
Its Hessian samples are the exact iterated centered differences.
On an affine patch the interpolation retains the same derivative
throughout the concentric patch of half the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open OrderedPhase.Wick (axisDerivative)
open Ward.Cubic (poly)

variable {a : Spacing} {M H : ℕ} {y z : Site} {f : Site → ℝ}
    {b : ℝ} {c : Fin 3 → ℝ} {p : Point 2}

theorem sample (a : Spacing) (f : Site → ℝ) (hy : y ∈ box M) :
    extend a M f (point a y) = f y :=
  (extend_local a f hy).eq_of_nhds.trans (Ward.Cubic.poly_center ..)

theorem derivative (a : Spacing) (f : Site → ℝ) (hy : y ∈ box M) (j : Fin 3) :
    fderiv ℝ (extend a M f) (point a y) (Pi.single j 1) = Ward.Cubic.linear a f y j := by
  rw [(extend_local a f hy).fderiv_eq (𝕜 := ℝ)]
  exact Ward.Cubic.derivative ..

theorem axis_local (a : Spacing) (f : Site → ℝ) (hy : y ∈ box M) (j : Fin 3) :
    ⇑(axisDerivative j (extend a M f)) =ᶠ[𝓝 (point a y)]
      fun p => fderiv ℝ (poly a f y) p (Pi.single j 1) := by
  filter_upwards [(extend_local a f hy).fderiv (𝕜 := ℝ)] with p hp
  change fderiv ℝ (extend a M f) p (Pi.single j 1) = _
  rw [hp]

theorem hessian (a : Spacing) (f : Site → ℝ) (hy : y ∈ box M) (i j : Fin 3) :
    fderiv ℝ (axisDerivative j (extend a M f)) (point a y) (Pi.single i 1) =
      diff a i (diff a j f) y := by
  rw [(axis_local a f hy j).fderiv_eq (𝕜 := ℝ)]
  exact Ward.Cubic.hessian ..

theorem affine_local (hz : z ∈ box (M/4)) (ho : 8*H ≤ M) (hH : 16 ≤ H)
    (hf : ∀ y, y-z ∈ box H → f y = b + ∑ i, c i * point a y i)
    (hp : ‖p - point a z‖ ≤ a.val * H / 2) :
    ⇑(extend a M f) =ᶠ[𝓝 p] fun q => b + ∑ i, c i * q i := by
  filter_upwards [inner_neighborhood hH hp] with q hq
  exact blend_eq (Q := poly a f) (inside hz ho hq) fun x hw =>
    Ward.Cubic.affine (fun y hy => hf y (active_stencil hH hq hw hy)) q

theorem affine (hz : z ∈ box (M/4)) (ho : 8*H ≤ M) (hH : 16 ≤ H)
    (hf : ∀ y, y-z ∈ box H → f y = b + ∑ i, c i * point a y i)
    (hp : ‖p - point a z‖ ≤ a.val * H / 2) (j : Fin 3) :
    fderiv ℝ (extend a M f) p (Pi.single j 1) = c j := by
  rw [(affine_local hz ho hH hf hp).fderiv_eq (𝕜 := ℝ)]
  have he : (fun q : Point 2 => b + ∑ i, c i * q i) =
      Ward.Cubic.lift 0 b (fun i _ => c i) := by
    funext q
    simp only [Ward.Cubic.lift,Pi.zero_apply,sub_zero,mul_comm]
  rw [he,Ward.Cubic.lift_derivative _ _ (fun _ => contDiff_const)]
  simp [Ward.Cubic.lift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
