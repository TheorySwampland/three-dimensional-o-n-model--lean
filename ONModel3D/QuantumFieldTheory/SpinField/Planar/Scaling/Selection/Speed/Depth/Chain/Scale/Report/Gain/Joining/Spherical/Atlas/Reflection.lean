module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Recipe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The common physical reflection is an affine isometry, so the
reflected half of the experiment requires no extra invariance input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

variable {R : Spacing} [DecidableEq I]
open Planar.Recovery.Strong.Magnetic (Window)

theorem physical_mirror (hc : ConformalLaw Q Δ) :
    MeasurePreserving mirrorField Q.toMeasure Q.toMeasure := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1,1,1]
  let b : Point 2 := ![1,0,0]
  have hA : A.transpose * A = 1 := by
    unfold A
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    have h : ∀ i : Fin 3, (![-1,1,1] : Fin 3 → ℝ) i * (![-1,1,1] : Fin 3 → ℝ) i = 1 :=
      fun i => by fin_cases i <;> norm_num
    simp only [h,Matrix.diagonal_one]
  have hp (x : Point 2) : A.mulVec x + b = Collision.Mirror.point (1/2) x := by
    funext i
    rw [Collision.Mirror.point_apply]
    fin_cases i <;> simp [A,b,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring
  have he : mirrorField = (fun ω : Field 2 => ω.comp (shiftTest A hA b)) := by
    funext ω
    apply ContinuousLinearMap.ext
    intro f
    rw [mirror_apply,ContinuousLinearMap.comp_apply]
    apply congrArg ω
    apply SchwartzMap.ext
    intro x
    rw [Letter.Packet.Field.Plane.mirror_test_apply]
    have hx := shift_image A hA b f (Collision.Mirror.point (1/2) x)
    rw [hp,Collision.Mirror.point_involutive] at hx
    exact hx.symm
  rw [he]
  exact shift_preserving A hA b hc

namespace Recipe

variable (c : Recipe I Q R) (s : Resolution) (hc : ConformalLaw Q Δ)

def sensor : Instrument s I := (c.realize s hc (physical_mirror hc)).instrument

theorem sensor_price : (c.sensor s hc).B = c.B := rfl

theorem sensor_projects (h : IntegrableWords Q) (m : ℕ) (i : Fin (s.count m))
    (hi : i ∈ s.side m) (j : I) (a : I → ℝ) :
    (∫ ω, word 0 ((c.outer j).map (send R s hc m i)) ω *
        ((c.sensor s hc).grid m).apply i (((c.sensor s hc).grid m).sample ω) a
      ∂Q.toMeasure) = a j := by
  have he := (c.realize s hc (physical_mirror hc)).project h m i j a
  change (∫ ω, word 0 (complete s (fun n t k => (c.outer k).map (send R s hc n t)) m i j) ω *
    ((c.sensor s hc).grid m).apply i (((c.sensor s hc).grid m).sample ω) a ∂Q.toMeasure) = a j at he
  rw [complete_side _ hi] at he
  exact he

end Recipe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
