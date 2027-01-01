module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Uniform

/-! Approximation of the spatial diagonal. The second
argument will stay fixed throughout the comparison, so no
modulus of continuity of the microscopic lattice point is
required. The breadth and center of the test can both move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

def nearby (F : Point 2 → Point 2 → ℝ) (y : Point 2) :=
  ∃ x z, F x z ≠ 0 ∧ ‖y-x‖ ≤ 1

structure Data (A h : ℝ) (F : Point 2 → Point 2 → ℝ) (b : Point 2 → ℝ)
    (q : Point 2 → Point 2) : Prop where
  one : 1 ≤ A
  small : 100*A^3*h ≤ 1
  positive : 0 < h
  continuous : Continuous (Function.uncurry F)
  width : Continuous b
  motion : Continuous q
  regular : ∀ y, 0 < b y
  skew : ∀ y, ‖q y‖ ≤ h
  compact : ∀ y z, F y z ≠ 0 → ‖y‖ ≤ A
  upper : ∀ y, nearby F y → b y ≤ A
  lower : ∀ y, nearby F y → 1 ≤ A*b y
  slope : ∀ y, nearby F y → ∀ z, nearby F z → |b y-b z| ≤ A*‖y-z‖
  norm : ∀ y z, ‖y-z‖ ≤ 12*h*A → |F y z| ≤ A
  change : ∀ y z, ‖y-z‖ ≤ 12*h*A → |F y z-F z z| ≤ A*√‖y-z‖

def sample (F : Point 2 → Point 2 → ℝ) (b : Point 2 → ℝ) (q : Point 2 → Point 2)
    (h : ℝ) (y z : Point 2) :=
  ((h*b y)⁻¹)^3 * localKernel (q y) ((h*b y)⁻¹ • (z-y)) * F y z

def input (b : Point 2 → ℝ) (q : Point 2 → Point 2) (y z : Point 2) : Input :=
  (1,b z/b y,q y)

def origin : Input := (1,1,0)

def fiber (F : Point 2 → Point 2 → ℝ) (b : Point 2 → ℝ) (q : Point 2 → Point 2)
    (h : ℝ) (z p : Point 2) :=
  let y := z - (h*b z) • p
  Source.Motion.form (input b q y z) p * F y z

def central (F : Point 2 → Point 2 → ℝ) (z p : Point 2) := kernel 1 p * F z z

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
