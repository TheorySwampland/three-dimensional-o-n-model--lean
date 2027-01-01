module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Sum the actual omitted tails once over centers and factor one full power of their exponential decay from the change of density. -/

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

def residue (k N : ℕ) (D : ℝ) := (k:ℝ)*((1+widthCost k N D)^(k+1)*(2*widthCost k N D))

theorem residue_nonneg (k N : ℕ) (hd : 0 < D) : 0 ≤ residue k N D := by
  have h := width_pos k N hd
  unfold residue
  positivity

theorem residue_bound (k N n : ℕ) (hd : 0 < δ) (hD : 0 < D) :
    Correction.loss k (widthCost k N D * exp (-(δ*cap N n))) ≤
      residue k N D * exp (-(δ*cap N n)) := by
  have h := width_pos k N hD
  have ht : exp (-(δ*cap N n)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  have h₁ := mul_le_of_le_one_right h.le ht
  unfold Correction.loss residue
  simp only [mul_assoc]
  gcongr

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

theorem rest_bound (hh : Homogeneous q) (hr : 2 ≤ r) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q r δ D (H i)) (N n : ℕ) :
    BoundedJet (table q hq (box (4*N))) k r (widthCost k N D*exp (-(δ*cap N n)))
      (rest H N n) := by
  let f (u : ↥(box N)) (x : Word A (4*N)) := term H N n u x - term H N (4*N/16) u x
  have he := Moment.sum univ (F := fun i y => testNorm k 1 (f i y))
    (by omega : 0 < r) (by positivity : 0 ≤ (k+1:ℝ)*((D+D)*exp (-(δ*cap N n))))
    (fun u _ => tail hq hh hr hd hD h n u)
  rw [card_univ,Fintype.card_coe] at he
  refine (he.mono ?_).dom fun y => ?_
  · unfold widthCost
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  rw [abs_of_nonneg (apply_nonneg ..),rest,total,total,← sum_sub_distrib]
  exact (map_sum_le_sum _ _ _).trans (le_abs_self _)

theorem tiny (hh : Homogeneous q) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q ((k+1)*32) δ D (H i)) (N n : ℕ) :
    BoundedJet (table q hq (box (4*N))) k 16 (residue k N D*exp (-(δ*cap N n)))
      (fun x => 1 - Shield.tilt (rest H N n x)) :=
  (Correction.relative (by decide : 0 < 16) (mul_pos (width_pos k N hD) (Real.exp_pos _))
    (rest_zero H N n) (rest_bound hq hh (by omega) hd hD h N n)).mono (residue_bound k N n hd hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
