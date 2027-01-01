module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Difference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare two true readings by their exterior predictions on the same sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}


variable {d : ℕ} {U W : Ω → Direction} {b : Ω → Y} {H P E : ℝ}

theorem reading_sub (p : Law Ω) (U f g : Ω → Direction) :
    reading p U (fun x => f x-g x) = reading p U f - reading p U g := by
  simp only [reading,average,mul_sub,sum_sub_distrib]

theorem reading_difference (hd : d ≤ k)
    (hU : BoundedJet p k 2 P U)
    (h : BoundedJet p k 2 A (fun x => f x-g x)) :
    |coeff d (reading p U f) - coeff d (reading p U g)| ≤ P*A := by
  rw [← map_sub,← reading_sub]
  exact (BoundedJet.product (r := 1) hU h).read hd

def centeredTest (p : Law Ω) (b : Ω → Y) (W f : Ω → Direction) :=
  fun x => f x - conditional p.mass b W f x

theorem via_exterior (hd : d ≤ k)
    (hU : BoundedJet p k 2 P U)
    (hf : |coeff d (reading p U (centeredTest p b W f))| ≤ A)
    (hg : |coeff d (reading p U (centeredTest p b W g))| ≤ B)
    (he : BoundedJet p k 2 E (fun x =>
      conditional p.mass b W f x - conditional p.mass b W g x)) :
    |coeff d (reading p U f) - coeff d (reading p U g)| ≤ A + P*E + B := by
  unfold centeredTest at hf hg
  rw [reading_sub,map_sub] at hf hg
  have hmid := reading_difference hd hU he
  rw [abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hf hmid)) hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
