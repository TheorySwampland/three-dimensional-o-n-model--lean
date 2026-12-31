module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Static
import Mathlib.Tactic.Ring

/-! An auxiliary variable for every positive input coefficient makes
the same finite posterior available in all sampled directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


open Critical Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open Letter.Packet.Field (Model)
open Letter
open LocalTest (Predicts weight_box)
open Axis (State Test Potential Law Kernel)
open Posterior (ray ray_zero ray_term single_apply)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    (T : Axis.Kernel v) (hT : ∀ x hx, Predicts (weight_box v.estimates x hx) cubes.box (T x))


variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Series ι (Axis.Test v) → (ι →₀ ℕ) → Module.End ℝ (Axis.Test v))
    (hS : Center.Test.Predicts v.estimates S)
    (H : Series ι (Axis.State v)) (h₀ : term 0 H = 0)
    (G : Series ι (Dual ℝ (Axis.Test v)))
    {a : ι → MvPowerSeries Unit ℝ} (ha : ∀ i, constantCoeff (a i) = 0)

include hT in
theorem covers : Center.Test.Predicts v.estimates T := fun x hx => (hT x hx).approaches

def motion := Center.Test.motion (E := ↥(Axis.State v)) v.homogeneous (v.U.I v.fixed) (v.U.C v.estimates) S H

def law :=
  lift (fun d => Dual.transpose (S (linear (v.U.I v.fixed) H) d)) G

include hT hS h₀ ha

set_option maxRecDepth 4096 in
theorem motion_pull :
    pull a (motion v S H) = Axis.advance v T (pull a H) := by
  have hh : term 0 (linear (v.U.I v.fixed) H) = 0 := by rw [term_linear,h₀,map_zero]
  unfold motion Center.Test.motion
  rw [Axis.pull_linear,Axis.pull_lift ha (Axis.pull_constant a
    (Axis.integrated hS (covers v T hT) ha hh)),Axis.pull_linear,Axis.pull_linear]
  rfl

theorem law_pull :
    pull a (law v S H G) = Axis.prior v T (pull a H) (pull a G) := by
  have hh : term 0 (linear (v.U.I v.fixed) H) = 0 := by rw [term_linear,h₀,map_zero]
  unfold law
  rw [Axis.pull_dual ha (Axis.kernel hS (covers v T hT) ha hh),Axis.pull_linear]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
