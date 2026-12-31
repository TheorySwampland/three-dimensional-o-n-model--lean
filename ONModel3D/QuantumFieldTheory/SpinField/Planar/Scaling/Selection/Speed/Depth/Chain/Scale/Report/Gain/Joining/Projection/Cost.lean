module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One exponential allowance for the two types of transitions.
It pays the three tails at their respective radii, as well as the
second moment of the untrimmed joint reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

variable {m b s L L' : ℕ} {c d e C D E T κ : ℝ}

def rate (d c e : ℝ) : ℝ := min (d/5) (min c e)

def price (m s : ℕ) (D C e E T κ : ℝ) :=
  max (budget m s D T κ) ((box m).card*D + C + E*(1-exp (-e))⁻¹)

theorem rate_pos (hd : 0 < d) (hc : 0 < c) (he : 0 < e) :
    0 < rate d c e := lt_min (by positivity) (lt_min hc he)

theorem priced (h : Trial.Radius b L' L) (hd : 0 < d) (he : 0 < e)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    budget m s D T κ ∈ Set.Icc 0 (price m s D C e E T κ) ∧
    expense m L L' d D c C e E ∈ Set.Icc 0 (price m s D C e E T κ * exp (-(rate d c e * L))) := by
  have hf : 0 < 1-exp (-e) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  have hi : rate d c e * L ≤ d*((3*L'+1:ℕ):ℝ) := by
    apply (mul_le_mul_of_nonneg_right (min_le_left (d/5) (min c e)) (Nat.cast_nonneg L)).trans
    have hx : (L:ℝ) ≤ 5*((3*L'+1:ℕ):ℝ) := by
      exact_mod_cast (show L ≤ 5*(3*L'+1) by have := h.length; omega)
    linarith only [mul_le_mul_of_nonneg_left hx hd.le]
  have hj : rate d c e * L ≤ c*(L:ℝ) :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _)
  have hk : rate d c e * L ≤ e*((3*L:ℕ):ℝ) :=
    mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
      (Nat.cast_le.mpr (show L ≤ 3*L by omega)) (Nat.cast_nonneg _) he.le
  refine ⟨⟨sq_nonneg _,le_max_left _ _⟩,⟨?_,?_⟩⟩
  · unfold expense error
    positivity
  unfold expense error price
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [add_mul (_+C),add_mul ((box m).card*D),← mul_assoc ((box m).card:ℝ)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hi)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hj)) hC))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hk)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
