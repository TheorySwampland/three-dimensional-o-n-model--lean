module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert
import Mathlib.Tactic.Ring

/-! An unbounded polynomial output of a finite Taylor formula
can be read against the clipped law at its reference L² price.
The factor grows only linearly with the depth of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {p q : Letters A} (Q : Sample B q) {L : Exhaustion} {N : ℕ} {w : ℕ → ℝ} {C : ℝ}

theorem piece (p : Letters A) (L : Exhaustion) (f : E) (n : ℕ) :
    |(Q.tower p L).piece n f| ≤ 2*‖Q.embed f‖ := by
  rw [Tower.piece_apply]
  refine (Clipping.bounded _ ((Q.tower p L).total _) _).trans ?_
  rw [Q.increment,Sample.slice,_root_.sub_apply,map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Q.localize_norm _ _) (Q.localize_norm _ _))

theorem finite (H : (Q.tower p L).Control w C) (f : (↥(L.box N) → A) → ℝ) :
    |H.correction (B.expand (L.box N) f)| ≤ (N:ℝ) * (2*‖Q.embed (B.expand (L.box N) f)‖) := by
  have hz (n) (hn : n ∉ range N) : (Q.tower p L).piece n (B.expand (L.box N) f) = 0 := by
    rw [Tower.piece_apply,value]
    exact sum_eq_zero fun x _ => by
      rw [increment_zero Q p L (le_of_not_gt (mt mem_range.mpr hn)) f x, mul_zero]
  rw [H.apply,tsum_eq_sum hz]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => piece Q p L _ n).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

theorem bound (H : (Q.tower p L).Control w C) (f : (↥(L.box N) → A) → ℝ) :
    |signed Q H (B.expand (L.box N) f)| ≤
      (1+2*(N:ℝ)) * Real.sqrt (∑ x, entries q (L.box N) x * f x ^ 2) := by
  let g := B.expand (L.box N) f
  have hh : |Q.law g| ≤ ‖Q.embed g‖ := Hilbert.law_bound q Q.positive (Q.embed g)
  rw [signed,_root_.add_apply,← Q.norm_expand,Real.sqrt_sq (norm_nonneg _)]
  refine (abs_add_le _ _).trans ((add_le_add hh (finite Q H f)).trans_eq ?_)
  unfold g
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
