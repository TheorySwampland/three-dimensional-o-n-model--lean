module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Lattice

/-! # Local cubics that reproduce the centered lattice Hessian -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

def lift (o : Point 2) (c : ℝ) (F : Fin 3 → Point 2 → ℝ) (p : Point 2) :=
  c + ∑ i, (p i - o i) * F i p

variable (a : Spacing) (f : Site → ℝ) (z : Site)

/-- Correction of the centered first derivative on a cubic monomial. -/
def linear (i : Fin 3) :=
  diff a i f z - a.val^2 / 6 * diff a i (diff a i (diff a i f)) z

def square (i j : Fin 3) : Point 2 → ℝ :=
  lift (point a z) (diff a i (diff a j f) z / 2)
    (fun k _ => diff a k (diff a i (diff a j f)) z / 6)

def slope (i : Fin 3) : Point 2 → ℝ :=
  lift (point a z) (linear a f z i) (square a f z i)

def poly : Point 2 → ℝ :=
  lift (point a z) (f z) (slope a f z)

theorem lift_center (o : Point 2) (c : ℝ) (F : Fin 3 → Point 2 → ℝ) :
    lift o c F o = c := by simp [lift]

theorem poly_center : poly a f z (point a z) = f z := lift_center ..

theorem lift_smooth (o : Point 2) (c : ℝ) {F : Fin 3 → Point 2 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) : ContDiff ℝ ∞ (lift o c F) := by
  unfold lift
  exact contDiff_const.add (ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).sub contDiff_const).mul (hf i))

theorem square_smooth (i j : Fin 3) : ContDiff ℝ ∞ (square a f z i j) :=
  lift_smooth _ _ (fun _ => contDiff_const)

theorem slope_smooth (i : Fin 3) : ContDiff ℝ ∞ (slope a f z i) :=
  lift_smooth _ _ (square_smooth a f z i)

theorem smooth : ContDiff ℝ ∞ (poly a f z) :=
  lift_smooth _ _ (slope_smooth a f z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
