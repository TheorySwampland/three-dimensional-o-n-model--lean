module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Weight
import Mathlib.Tactic.Positivity

/-! All moments of the retained local potential are charged on the original fine table, including the constant-only case. -/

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

def slot (k N : ℕ) (D : ℝ) := (k+1:ℝ)*((4*N+1:ℝ)*D)

def sumCost (k N : ℕ) (D : ℝ) := (box N).card * slot k N D

theorem slot_pos (k N : ℕ) (hd : 0 < D) : 0 < slot k N D := by unfold slot;positivity

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

theorem atom (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q r δ D (H i)) (n : ℕ) (u : ↥(box N)) :
    BoundedJet (table q hq (box (4*N))) k r (slot k N D) (term H N n u) := by
  refine Correction.stack hr (by positivity) ?_
  intro i hi
  cases i with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,zero]
    exact Moment.uniform _ _ (by positivity) (fun _ => by rw [abs_zero];positivity)
  | succ j =>
    simp only [term,clause_succ]
    have hc : ((cap N n + 1:ℕ):ℝ) ≤ 4*N+1 := by
      exact_mod_cast (by unfold cap;omega : cap N n+1 ≤ 4*N+1)
    exact ((table_crop hq hh (support n u)).moment _).mpr
      ((Update.Ring.partial_price hq hr hd (h _ hi) _).mono
        (mul_le_mul_of_nonneg_right hc hD.le))

theorem total_bound (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q r δ D (H i)) (N n : ℕ) :
    BoundedJet (table q hq (box (4*N))) k r (sumCost k N D) (total H N n) := by
  have he := Moment.sum univ (F := fun i y => testNorm k 1 (term H N n i y)) hr
    (slot_pos k N hD).le (fun u _ => atom hq hh hr hd hD h n u)
  rw [card_univ,Fintype.card_coe] at he
  refine he.dom fun y => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  exact (map_sum_le_sum _ _ _).trans (le_abs_self _)

include hq in
theorem term_moment (hh : Homogeneous q) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q (max 1 (exponent k)) δ D (H i))
    (n : ℕ) (u : ↥(box N)) :
    ∑ y, entries q (box (4*N)) y * (1+testNorm k 1 (term H N n u y))^(exponent k) ≤
      (1+slot k N D)^(exponent k) := by
  by_cases hz : exponent k = 0
  · simpa only [hz,pow_zero,mul_one] using! (table q hq (box (4*N))).total.le
  have hr := Nat.pos_of_ne_zero hz
  have hx := atom hq hh hr hd hD (H := H) (k := k)
    (fun i hi => (h i hi).mono (le_max_right ..) le_rfl le_rfl) n u
  have h₁ : Moment (table q hq (box (4*N))) (exponent k) 1 (fun _ => 1) :=
    Moment.uniform _ _ zero_le_one (by simp)
  have he := (sharp_add hr h₁ hx).bound
  have hp (y) : 0 ≤ 1 + testNorm k 1 (term H N n u y) := add_nonneg zero_le_one (apply_nonneg ..)
  simpa only [Law.mean,abs_of_nonneg (hp _)] using! he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
