module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
import Mathlib.Tactic.Positivity

/-! Price the loss between two nested radii by subtracting the two convergent tails of the same original potential. -/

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

open Meet.Reading (Hilbert project)
open Recovery.Layer.Band.Tree (extract)

def widthCost (k N : ℕ) (D : ℝ) := ((box N).card+1:ℝ)*((k+1:ℝ)*(D+D))

theorem width_pos (k N : ℕ) (hd : 0 < D) : 0 < widthCost k N D := by
  unfold widthCost
  positivity

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

theorem partial_gap (hr : 2 ≤ r) (hd : 0 < δ) {V : Layers A}
    (h : Decays q r δ D V) (hn : n ≤ N) :
    Moment (table q hq (box N)) r ((D+D)*exp (-(δ*n)))
      ((partialWord V n ∘ extract hn) - partialWord V N) := by
  refine NormLE.word ?_ (by omega) hq
  rw [← (Hilbert.tests q).expand_sub (box N) _ _,partial_expand]
  change NormLE q r _ ((Hilbert.tests q).expand (box N)
    (partialWord V n ∘ Meet.Reading.project (Critical.Cut.box_subset hn)) - _)
  rw [← (Hilbert.tests q).expand_refine (Critical.Cut.box_subset hn),partial_expand]
  have ht (j : ℕ) (hj : n ≤ j+1) := (layers_tail hr hd h (j+1)).mono
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hd.le))) h.nonneg)
  have he := (ht N (by omega)).sub (ht n (by omega)) (by omega)
  rw [sub_sub_sub_cancel_left] at he
  rwa [add_mul]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem abbreviated (H : ℕ → Layers A) (u : ↥(box N)) (y : Word A (4*N)) :
    term H N (4*N/16) u y =
      clause H (4*N/16) (crop (move_inside u.property (by omega : N+4*N/16 ≤ 4*N)) y) := by
  ext i
  cases i with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      zero,clause_zero]
  | succ j =>
    rw [← tick_inside H y j u,clause_succ,Node.tick_mem _ _
      (Critical.Cut.box_subset (by omega : N ≤ 3*(4*N)/4) u.property)]

theorem tail (hh : Homogeneous q) (hr : 2 ≤ r) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q r δ D (H i)) (n : ℕ) (u : ↥(box N)) :
    BoundedJet (table q hq (box (4*N))) k r ((k+1:ℝ)*((D+D)*exp (-(δ*cap N n))))
      (fun y => term H N n u y - term H N (4*N/16) u y) := by
  refine Correction.stack (by omega) (by positivity) ?_
  intro i hi
  cases i with
  | zero =>
    simp only [map_sub,coeff_zero_eq_constantCoeff_apply,zero,sub_zero]
    exact Moment.uniform _ _ (by positivity) (fun _ => by rw [abs_zero];positivity)
  | succ j =>
    have hx := move_inside u.property (by omega : N+4*N/16 ≤ 4*N)
    have hc : cap N n ≤ 4*N/16 := min_le_right ..
    simp only [map_sub,abbreviated]
    simp only [term,clause_succ]
    exact ((table_crop hq hh hx).moment _).mpr (partial_gap hq hr hd (h _ hi) hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
