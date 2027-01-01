module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ward observables in the original physical chart. Variation
includes the motion of the source cutoff. At a fixed marked center
both the log length and the value of the field are stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

def dilation (o : Point 2) : Velocity := ⟨0,o,1,0⟩

def special (i : Fin 3) : Velocity := ⟨i,0,0,1⟩

def variation (F : Frame) (a : Velocity) (f ω : Point 2 → ℝ) (x : Point 2) :=
  -fderiv ℝ f x (a.value x) - codim F.ν (F.t+ω x) * a.weight x * f x

def scalar (F : Frame) (a : Velocity) (f ω : Point 2 → ℝ) :=
  F.mean f (F.field (variation F a f ω))

def marked (F : Frame) (u : ℝ) (i : Fin 3) (f ω : Point 2 → ℝ) :=
  let g := variation F (special i) f ω
  F.mean f (-(bulk F u 0 f * F.field (F.removed u 0 g))) +
    cov F f (F.insert u 0 f ω) (F.field g)

def total (F : Frame) (v L : ℝ) (f ω : Point 2 → ℝ) :=
  ∑ z ∈ box (F.extent L), F.clip L z * F.one v z f ω

theorem dilation_value (o x : Point 2) : (dilation o).value x = o+x := by
  funext j
  simp [Velocity.value,dilation]

theorem dilation_weight (o x : Point 2) : (dilation o).weight x = 1 := by
  simp [Velocity.weight,dilation]

theorem special_value (i : Fin 3) (x : Point 2) :
    (special i).value x = Velocity.quadratic i x := by
  funext j
  simp [Velocity.value,special]

theorem special_weight (i : Fin 3) (x : Point 2) : (special i).weight x = 2*x i := by
  simp [Velocity.weight,special]

theorem special_zero (F : Frame) (i : Fin 3) (f ω : Point 2 → ℝ) :
    variation F (special i) f ω 0 = 0 := by
  have he : (special i).value 0 = 0 := by
    funext j
    simp [special_value,Velocity.quadratic]
  simp [variation,he,special_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
