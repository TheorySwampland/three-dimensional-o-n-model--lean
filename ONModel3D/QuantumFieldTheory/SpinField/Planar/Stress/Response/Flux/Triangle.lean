module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! Oriented triangles for the rigid-motion chain. The square parameters
trace the rays from the first vertex to the opposite edge. The factor s
is the Jacobian of this parametrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


/-- Pointwise vector field associated with the three scalar tests. -/
def field (v : Fin 3 → RealTest) (x : Point 2) : Point 2 := fun i => v i x

theorem field_smooth (v : Fin 3 → RealTest) : ContDiff ℝ ∞ (field v) :=
  contDiff_pi.mpr fun i => (v i).smooth _

def ray (x y z : Point 2) (t : ℝ) : Point 2 := y - x + t • (z - y)

def point (x y z : Point 2) (s t : ℝ) : Point 2 := x + s • ray x y z t

def triangle (v : Point 2 → Point 2) (x y z : Point 2) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    s * (v (point x y z s t) ⬝ᵥ ((y - x) ⨯₃ (z - x)))

def line (ψ : RealTest) (x y : Point 2) : ℝ :=
  ∫ t in (0 : ℝ)..1, ψ (x + t • (y - x)) * (y - x) 2

theorem line_swap (ψ : RealTest) (x y : Point 2) : line ψ y x = -line ψ x y := by
  let g := fun t : ℝ => ψ (x + t • (y - x)) * (y - x) 2
  have h := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1
  rw [sub_self, sub_zero] at h
  change _ = -(∫ t in (0 : ℝ)..1, g t)
  rw [← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have he : x + (1 - t) • (y - x) = y + t • (x - y) := by module
  simp only [g, he, Pi.sub_apply]
  ring

/-- The edge cutoff preserves the exact alternating boundary relation,
even when the triangle is large. -/
def cutLine (ψ : RealTest) (x y : Point 2) : ℝ :=
  if radius (x - y) ≤ 1 then line ψ x y else 0

theorem cutLine_swap (ψ : RealTest) (x y : Point 2) :
    cutLine ψ y x = -cutLine ψ x y := by
  rw [cutLine, cutLine, ← neg_sub x y, Geometry.radius_neg, line_swap]
  split <;> simp

def boundary (ψ : RealTest) : Mesh.Chain.Flux := Mesh.Chain.edgeFlux (cutLine ψ)

theorem boundary_closed (ψ : RealTest) : Mesh.Chain.ClosedFlux (boundary ψ) :=
  Mesh.Chain.edgeFlux_closed (cutLine_swap ψ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
