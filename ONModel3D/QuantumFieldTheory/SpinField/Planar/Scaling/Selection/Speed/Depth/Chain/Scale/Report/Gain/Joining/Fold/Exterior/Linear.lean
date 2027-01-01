module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover linear dependence on the input test after estimating a unit test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}

open PowerSeries WordJet WordJet.Refine

variable {X I : Type} [Fintype X] {p : Law X} {r : ℕ}

theorem scale {F : X → Direction} (h : BoundedJet p k r M F) {t : ℝ} (ht : 0 < t) :
    BoundedJet p k r (t*M) (fun x => PowerSeries.C t * F x) := by
  refine (Moment.mul h (g := fun _ => t) ht.le (fun _ => (abs_of_pos ht).le)).dom fun x => ?_
  rw [test_scale,abs_of_pos ht]

theorem times (p : Law X) (u : X → I) (W f : X → Direction) (t : ℝ) (x : X) :
    conditional p.mass u W (fun y => PowerSeries.C t * f y) x =
      PowerSeries.C t * conditional p.mass u W f x := by
  have he : (fun y => W y * (PowerSeries.C t * f y)) =
      fun y => W y * f y * PowerSeries.C t := funext fun _ => by ring
  rw [conditional,he,project_mul (V := fun _ => PowerSeries.C t) _ _ (fun _ _ _ => rfl),
    conditional]
  ring

omit [Fintype A] in
theorem Local.times {f : Word A n → Direction} (h : Local k f) (t : ℝ) :
    Local k (fun x => PowerSeries.C t * f x) := by
  intro i hi x y e
  change coeff i (PowerSeries.C t * f x) = coeff i (PowerSeries.C t * f y)
  rw [coeff_C_mul,coeff_C_mul]
  exact congrArg (t * ·) (h _ hi _ _ e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
