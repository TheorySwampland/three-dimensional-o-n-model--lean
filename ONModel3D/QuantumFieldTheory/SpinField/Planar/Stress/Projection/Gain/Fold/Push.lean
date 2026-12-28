module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Pair
import Mathlib.Tactic.Abel

/-!
# Moving the two windows apart in a single step

The difference of the translated products factors as a positive odd
part and a positive window. Its odd part is therefore positive too.
This permits the comparison directly in reflection norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open QFTInfra.LatticeMaximalCorrelation (shift shift_shift)

variable {a b d l : ℕ}

theorem Monomial.parity (h : Monomial X) : flip X = X ∨ flip X = -X := by
  induction h with
  | one => exact .inl rfl
  | plus i x _ =>
    left
    rw [Fold.plus, flip_add, flip_leg, flip_leg, M_M, add_comm]
  | minus i x _ =>
    right
    unfold Fold.minus
    split <;> rw [flip_sub, flip_leg, flip_leg, M_M, neg_sub]
  | mul _ _ hf hg =>
    rw [flip_mul]
    rcases hf with h | h <;> rcases hg with g | g <;> simp [h,g]

theorem Positive.skew (h : Positive X) : Positive (skew X) := by
  induction h with
  | basic h =>
    unfold Fold.skew
    rcases h.parity with he | he
    · rw [he, sub_self]; exact .zero
    · rw [he, sub_neg_eq_add]; exact .add (.basic h) (.basic h)
  | smul ha _ ih =>
    rw [Fold.skew, flip_smul, ← smul_sub]
    exact ih.smul ha
  | add _ _ ih il =>
    rw [Fold.skew, flip_add, add_sub_add_comm]
    exact ih.add il

theorem Compare.positive (h : Compare X X) : Positive X := by
  have hp := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
    (h.even.positive.add h.odd.positive)
  convert hp using 1
  funext ω
  simp only [symm, skew, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  ring

theorem flip_window (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2) :
    flip (window ν r i) = window ν r i := by
  funext ω
  refine Finset.sum_bij (fun x _ => M x) (fun _ hx => M_mem.mpr hx)
    (fun _ _ _ _ h => M_injective h) ?_ ?_
  · exact fun x hx => ⟨_, M_mem.mpr hx, M_M x⟩
  · exact fun _ _ => rfl

theorem flip_shift (x : Site) (X : Observable) :
    flip (shift x X) = shift (M x) (flip X) := by
  funext ω
  refine congrArg X (funext fun y => ?_)
  exact congrArg ω ((Parity.axial 0).add x y)

theorem flip_pow (n : ℕ) (X : Observable) : flip (X^n) = (flip X)^n := rfl

theorem M_offset (l : ℕ) : M (offset l) = -offset l := by
  funext i
  by_cases hi : i = 0 <;> simp [M_apply, offset, hi]

theorem offset_add (r l : ℕ) : offset (r+l) = offset r + offset l := by
  funext i
  by_cases hi : i = 0 <;> simp [offset, hi]

theorem offset_mem (r : ℕ) : offset r ∈ box r := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro i
  by_cases hi : i = 0 <;> simp [offset, hi]

theorem neg_offset_mem (r : ℕ) : -offset r ∈ box r := by
  rw [← M_offset, M_mem]
  exact offset_mem r

theorem side_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) :
    side ν r l 0 = shift (-offset l) (window ν r 0) := by
  rw [side, top, ite_eq_left rfl, M_offset]

theorem side_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) :
    side ν r l 1 = shift (offset l) (window ν r 1) := by
  rw [side, top, ite_eq_right (by decide : (1:Fin 2) ≠ 0)]

theorem shifted_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (r d l a b : ℕ) :
    shift (offset d) (pair ν r l a b) =
      (shift (offset d - offset l) (window ν r 0))^a * (side ν r (d+l) 1)^b := by
  rw [pair, side_zero, side_one, side_one, offset_add, sub_eq_add_neg,
    ← shift_shift, ← shift_shift]
  rfl

theorem push_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (r d a b : ℕ) :
    shift (offset r) (pair ν r (d+r) a b) - shift (offset (d+r)) (pair ν r r a b) =
      skew ((side ν r d 0)^a) * (side ν r (d+r+r) 1)^b := by
  rw [shifted_pair, shifted_pair, show r+(d+r) = d+r+r by omega, offset_add d r,
    show offset r - (offset d + offset r) = -offset d by abel,
    add_sub_cancel_right, skew, flip_pow, side_zero, flip_shift, flip_window, sub_mul,
    show M (-offset d) = offset d by rw [← M_offset, M_M]]

theorem push_positive (ν : ProbabilityMeasure (SpinConfiguration 2)) (hr : r ≤ d) (a b : ℕ) :
    Positive (shift (offset r) (pair ν r (d+r) a b) - shift (offset (d+r)) (pair ν r r a b)) := by
  rw [push_eq]
  exact ((side_compare ν hr 0).positive.pow a).skew.mul
    ((side_compare ν (by omega : r ≤ d+r+r) 1).positive.pow b)

theorem push_dominates (ν : ProbabilityMeasure (SpinConfiguration 2)) (hr : r ≤ d) (a b : ℕ) :
    let L := pair ν r (d+r) a b
    let S := pair ν r r a b
    Dominates (skew L + skew (shift (offset r) L - L) + skew (S - shift (offset (d+r)) S))
      (skew S) := by
  intro L S
  have hh := (push_positive ν hr a b).skew
  apply (Dominates.refl (skew_pair ν le_rfl a b)).enlarge
  convert hh using 1
  unfold L S
  simp only [skew, flip_sub]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
