module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Velocity
import Mathlib.Tactic.Ring

/-! Real Schwartz windows for each of the two velocities, with the
Jacobian entirely in the axial part. The contact only tests the
constant and the first time moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Motion

open Critical QFTInfra.Foundation LineDeriv
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (coord coord_apply)
open Selection.Observation (generator generator_apply)
open UniqueCFT (timeWardVariation wardVector sqLength)

def mark : Motion → RealTest → RealTest
  | dilation, f => f
  | special, f => (2 : ℝ) • coord 0 f

def transport : Motion → RealTest → RealTest
  | dilation, f => generator f
  | special, f => (2 : ℝ) • coord 0 (generator f) +
      ∑ i, coord i (coord i (axisDerivative 0 f))

def stretch : Motion → RealTest → RealTest
  | dilation, f => (-3 : ℝ) • (f + coord 0 (axisDerivative 0 f))
  | special, f => (-3 : ℝ) • (special.mark f + coord 0 (coord 0 (axisDerivative 0 f)))

def slide (m : Motion) (f : RealTest) := m.transport f - m.stretch f

theorem mark_apply (m : Motion) (f : RealTest) (x : Point 2) :
    m.mark f x = m.weight x * f x := by
  cases m <;> simp [mark, weight, coord_apply, mul_assoc]

theorem stretch_apply (m : Motion) (f : RealTest) (x : Point 2) :
    m.stretch f x = -fderiv ℝ f x (m.axial x) - 3 * m.weight x * f x := by
  cases m <;> simp only [stretch, axial, mark_apply, weight, smul_apply, smul_eq_mul,
    add_apply, coord_apply, map_smul, axisDerivative, lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] <;> ring

theorem transport_apply (m : Motion) (f : RealTest) (x : Point 2) :
    m.transport f x = -fderiv ℝ f x (m.field x) - 3 * m.weight x * f x := by
  cases m with
  | dilation => rw [transport, field, generator_apply, weight]; ring
  | special =>
    have hlen : sqLength x = ∑ i : Fin 3, x i * x i := rfl
    simp only [transport, field, generator_apply, weight, smul_apply, smul_eq_mul,
      add_apply, coord_apply, wardVector, hlen, single_dotProduct, map_smul, map_sub,
      axisDerivative, lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      Fin.sum_univ_three]
    simp only [one_mul]
    ring

theorem slide_apply (m : Motion) (f : RealTest) (x : Point 2) :
    m.slide f x = -fderiv ℝ f x (m.shear x) := by
  simp only [slide, sub_apply, transport_apply, stretch_apply, shear, map_sub]
  ring

theorem special_apply (f : RealTest) (x : Point 2) (d : ℝ) :
    timeWardVariation d f x = special.transport f x + d * special.mark f x := by
  rw [timeWardVariation, transport_apply, field, mark_apply, weight]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Motion
end
