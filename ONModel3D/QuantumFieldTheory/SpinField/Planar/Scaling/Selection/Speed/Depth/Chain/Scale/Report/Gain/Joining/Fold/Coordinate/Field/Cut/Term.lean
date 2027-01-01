module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Local


/-! Retain exactly the requested inner radius at every marked center. Outside this range the original exterior is kept separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Finset PowerSeries WordJet WordJet.Refine UniqueCFT.Report Reference Marginal
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open Update (Layers)
open Meet.Taylor (table)
open Word.Survey (Sheet)
open Real (exp)
open scoped Classical

variable {A : Type} {k N n r : ℕ} {D δ : ℝ}
    {H : ℕ → Layers A}

def cap (N n : ℕ) := min n (4*N/16)

def clause (H : ℕ → Layers A) (s : ℕ) (x : Word A s) : Direction :=
  PowerSeries.mk fun i => match i with
    | 0 => 0
    | j+1 => partialWord (H j) s x

theorem clause_zero (H : ℕ → Layers A) (s : ℕ) (x : Word A s) :
    constantCoeff (clause H s x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,clause,coeff_mk]

theorem clause_succ (H : ℕ → Layers A) (s : ℕ) (x : Word A s) (j : ℕ) :
    coeff (j+1) (clause H s x) = partialWord (H j) s x := by rw [clause,coeff_mk]

theorem support (n : ℕ) (u : ↥(box N)) :
    StatisticalMechanics.move u.val (box (cap N n)) ⊆ box (4*N) :=
  move_inside u.property (by unfold cap;omega)

def term (H : ℕ → Layers A) (N n : ℕ) (u : ↥(box N)) (y : Word A (4*N)) :=
  clause H (cap N n) (crop (support n u) y)

def total (H : ℕ → Layers A) (N n : ℕ) (y : Word A (4*N)) :=
  ∑ u, term H N n u y

theorem zero (H : ℕ → Layers A) (N n : ℕ) (u : ↥(box N)) (y : Word A (4*N)) :
    constantCoeff (term H N n u y) = 0 := clause_zero ..

theorem total_zero (H : ℕ → Layers A) (N n : ℕ) (y : Word A (4*N)) :
    constantCoeff (total H N n y) = 0 := by
  rw [total,map_sum]
  exact sum_eq_zero fun _ _ => zero ..

theorem applies (H : ℕ → Layers A) (N n : ℕ) :
    Applies n (term H N n) := by
  intro u y z he
  refine congrArg (clause _ _) (funext fun j => he (atSite (support n u) j) ?_)
  change u.val + j.val - u.val ∈ box n
  rw [add_sub_cancel_left]
  exact Critical.Cut.box_subset (min_le_left ..) j.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
