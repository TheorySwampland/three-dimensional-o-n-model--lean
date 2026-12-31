module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Side
import Mathlib.Tactic.Ring

/-! Restoring the masses of arbitrary vector states. A zero state
uses an arbitrary unit representative and makes no contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction direction_unit)
open Refined.Valuation (Grid Strips four)
open Refined.Form (conditional information exterior)
open Corner.Mix (reading)

variable {ι : Type*} [DecidableEq ι] {X Y : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y Ω : H}

def scale (a : ℝ) (f : Finset ι → ℝ) := fun S => a*f S

theorem project_scale (p : Strips ι) (a : ℝ) (f : Finset ι → ℝ) :
    p.project (scale a f) = scale a (p.project f) := by
  funext S
  simp only [Strips.project,scale,mul_sub,mul_add,mul_sum]

theorem four_scale (a : ℝ) (f : Finset ι → ℝ) (U X Y : Finset ι) :
    four (scale a f) U X Y = a*four f U X Y := by
  simp only [four,scale,mul_sub,mul_add]

theorem energy_scale (p : Grid ι) (a : ℝ) (f : Finset ι → ℝ) :
    p.energy (scale a f) = scale a (p.energy f) := by
  rw [Grid.energy,Grid.energy,Grid.project,Grid.project,project_scale,project_scale,project_scale]
  funext S
  simp only [Pi.sub_apply,scale,mul_sub]

structure UnitRay (x y : H) : Prop where
  unit : ‖y‖ = 1
  given : x ≠ 0 → direction x = y

namespace UnitRay

variable (h : UnitRay x y)
include h

theorem read (P : VonNeumannAlgebra H) (Ω : H) :
    Corner.Mix.reading P x Ω = ‖x‖^2*Corner.Mix.reading P y Ω := by
  by_cases hx : x = 0
  · simp [hx,Corner.Mix.reading]
  simp only [Corner.Mix.reading,h.given hx,direction_unit h.unit,h.unit,one_pow,one_mul]

theorem gap (P Q : VonNeumannAlgebra H) (Ω : H) :
    exterior P Q x Ω = ‖x‖^2*exterior P Q y Ω := by
  have he : Read.Mix.value P Q.commutant x = ‖x‖^2*Read.Mix.value P Q.commutant y := by
    by_cases hx : x = 0
    · simp [hx,Read.Mix.value]
    simp only [Read.Mix.value,h.given hx,direction_unit h.unit,h.unit,one_pow,one_mul]
  rw [exterior,exterior,he,h.read,h.read Q,h.read (truncateRail Q P)]
  ring

theorem cut (P Q R : VonNeumannAlgebra H) (Ω : H) :
    conditional P Q R x Ω = ‖x‖^2*conditional P Q R y Ω := by
  have he : information P Q R x = ‖x‖^2*information P Q R y := by
    by_cases hx : x = 0
    · simp [hx,information]
    simp only [information,h.given hx,direction_unit h.unit,h.unit,one_pow,one_mul]
  rw [conditional,conditional,he,h.read (join P Q),h.read (join P R),h.read P,h.read (join (join P Q) R)]
  ring

theorem value (M : Finset ι → VonNeumannAlgebra H) (X Y : Finset ι)
    (P Q R : VonNeumannAlgebra H) (p : Grid ι) (Ω : H) (f : Finset ι → ℝ) :
    side M X Y P Q R p x Ω (scale (‖x‖^2) f) = ‖x‖^2*side M X Y P Q R p y Ω f := by
  rw [side,side,rail,rail,h.gap P Q,h.gap Q R,h.gap P R,h.unit,h.read,energy_scale,four_scale]
  ring

end UnitRay
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
end
