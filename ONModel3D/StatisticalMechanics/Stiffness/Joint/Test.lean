module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic

/-! Test functions for the joint limit of a current and one spin component. A
test has three components for the current and one for the spin. Reflections act on
the current components as on a vector field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)

/-- The components of the current are indexed by `some i`, the spin by `none`. -/
abbrev Test : Type := Option (Fin 3) → RealTest

/-- A test of the current alone. -/
def cur : (Fin 3 → RealTest) →ₗ[ℝ] Test :=
  LinearMap.pi fun a => a.elim 0 fun i => LinearMap.proj i

/-- A test of the spin alone. -/
def spin : RealTest →ₗ[ℝ] Test := LinearMap.single ℝ (fun _ => RealTest) none

@[simp] theorem cur_some (u : Fin 3 → RealTest) (i : Fin 3) : cur u (some i) = u i := rfl

@[simp] theorem cur_none (u : Fin 3 → RealTest) : cur u none = 0 := rfl

@[simp] theorem spin_some (f : RealTest) (i : Fin 3) : spin f (some i) = 0 := by simp [spin]

@[simp] theorem spin_none (f : RealTest) : spin f none = f := by simp [spin]

theorem eq_cur_add_spin (v : Test) : v = cur (fun i => v (some i)) + spin (v none) := by
  funext a
  cases a <;> simp

/-- All components have compact support. -/
def Compact {ι : Type} (v : ι → RealTest) : Prop := ∀ a, HasCompactSupport (⇑(v a))

/-- Translate every component by `x`. -/
def shift (x : Point 2) (v : Test) : Test := fun a => shiftProbe x (v a)

theorem shift_apply (x : Point 2) (v : Test) (a : Option (Fin 3)) (y : Point 2) :
    shift x v a y = v a (y - x) := rfl

/-- Composition of a scalar test with a coordinate or diagonal reflection. -/
def compFlip (w : Normal) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ w.mirror.reflect

theorem compFlip_apply (w : Normal) (f : RealTest) (y : Point 2) :
    compFlip w f y = f (w.mirror.reflect y) := rfl

/-- Reflect a test. The current components form a vector field. -/
def flip (w : Normal) (v : Test) : Test
  | none => compFlip w (v none)
  | some i => ∑ j, w.mirror.reflect (Pi.single j 1) i • compFlip w (v (some j))

/-- The gradient of a scalar test. -/
def grad (g : RealTest) : Fin 3 → RealTest := fun i => axisDerivative i g

/-- The curl of a vector test, with cyclic indices. -/
def curl (h : Fin 3 → RealTest) : Fin 3 → RealTest := fun i =>
  axisDerivative (i+1) (h (i+2)) - axisDerivative (i+2) (h (i+1))

/-- The divergence of a vector test. -/
def div (u : Fin 3 → RealTest) : RealTest := ∑ i, axisDerivative i (u i)

/-- The inner product of two vector tests. -/
def dot (u v : Fin 3 → RealTest) : ℝ := ∑ i, ∫ y, u i y * v i y

/-- First variation of a joint field under a rotation by a small smooth angle:
the current responds by its contact coefficient `c` and the spin by its mean `m`. -/
def variation (c m : ℝ) (g : RealTest) (v : Test) : ℝ :=
  c * dot (grad g) (fun i => v (some i)) + m * ∫ y, g y * v none y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
