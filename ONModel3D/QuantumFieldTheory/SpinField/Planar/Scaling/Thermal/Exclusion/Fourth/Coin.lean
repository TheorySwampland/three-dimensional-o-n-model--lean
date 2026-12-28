module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real coordinate of one bond. Multiplying the conditional coin
probability by the Gibbs density leaves an exact exponential series
in which every used interaction slot forces its bond open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Finset Filter Real
open scoped Topology

namespace Coin

def mass (x : ℝ) (w : Bool) : ℝ :=
  if w then exp x - exp (-|x|) else exp (-|x|)

def empty (x : ℝ) (w : Bool) : ℝ :=
  if w then 1 - exp (-|x|) else exp (-|x|)

def forced (w : Bool) : ℝ := if w then 1 else 0

theorem mass_eq (x : ℝ) (w : Bool) :
    mass x w = exp x * (if w then 1 - exp (-(2 * max x 0)) else exp (-(2 * max x 0))) := by
  have h : exp x * exp (-(2 * max x 0)) = exp (-|x|) := by
    rw [← exp_add]
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring_nf
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring_nf
  cases w <;> simp [mass, mul_sub, h]

theorem empty_nonneg (x : ℝ) (w : Bool) : 0 ≤ empty x w := by
  cases w
  · exact (exp_pos _).le
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))

variable {S J : Type} [Fintype S] [Fintype J] [DecidableEq S]

def assign (f : J → S) (x : S → ℝ) (w : S → Bool) :=
  ∏ s, if ∃ j, f j = s then forced (w s) else empty (x s) (w s)

theorem assign_nonneg (f : J → S) (x : S → ℝ) (w : S → Bool) :
    0 ≤ assign f x w :=
  prod_nonneg fun _ _ => ite_nonneg (ite_nonneg zero_le_one le_rfl) (empty_nonneg _ _)

theorem assign_open {f : J → S} {x : S → ℝ} {w : S → Bool}
    (h : assign f x w ≠ 0) (j : J) : w (f j) = true := by
  by_contra hn
  apply h
  refine prod_eq_zero (mem_univ (f j)) ?_
  rw [ite_eq_left (show ∃ i, f i = f j from ⟨j,rfl⟩)]
  exact ite_eq_right hn

theorem sum_assign (f : J → S) (x : S → ℝ) :
    ∑ w, assign f x w = 1 := by
  let G (s : S) (b : Bool) := if ∃ j, f j = s then forced b else empty (x s) b
  have he (s : S) : ∑ b, G s b = 1 := by
    unfold G
    rw [Fintype.sum_bool]
    split <;> simp [forced, empty]
  rw [show (∑ w, assign f x w) = ∏ s, ∑ b, G s b from (Fintype.prod_sum G).symm]
  exact prod_eq_one fun s _ => he s

theorem assign_congr (f : J → S) {x y : S → ℝ} (h : ∀ s, |x s| = |y s|) (w : S → Bool) :
    assign f x w = assign f y w := by simp only [assign, empty, h]

theorem continuous_assign {X : Type} [TopologicalSpace X] (f : J → S)
    {u : X → S → ℝ} (h : ∀ s, Continuous (fun z => u z s)) (w : S → Bool) :
    Continuous fun z => assign f (u z) w := by
  refine continuous_finsetProd _ fun s _ => ?_
  by_cases hs : ∃ j, f j = s
  · simp only [hs, ite_true]
    exact continuous_const
  simp only [hs, ite_false, empty]
  cases w s
  · exact (h s).abs.neg.rexp
  · exact continuous_const.sub (h s).abs.neg.rexp

theorem mass_closed (x : ℝ) (w : Bool) (hx : x ≤ 0) :
    mass x w = if w then 0 else exp x := by
  cases w <;> simp [mass, abs_of_nonpos hx]

end Coin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
