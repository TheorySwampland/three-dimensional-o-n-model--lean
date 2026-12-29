module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Local
import Mathlib.Tactic.Linarith

/-! Bounded partial sums of weighted squared increments are stable
under products and inverses of the sampled vacuum unitaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Geometry.Wedge Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : ℕ → Motion E} {x : E}

def Bounded (U : ℕ → Motion E) (x : E) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, (2:ℝ)^n * dist (U n x) x ^ 2 ≤ C

theorem Bounded.one (x : E) : Bounded (fun _ => 1) x :=
  ⟨0, fun _ => by simp⟩

theorem Bounded.inv (h : Bounded U x) : Bounded (fun n => (U n)⁻¹) x := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun N => Eq.trans_le ?_ (hC N)⟩
  refine sum_congr rfl fun n _ => ?_
  change (2:ℝ)^n * dist ((U n).symm x) x ^ 2 = _
  rw [← (U n).isometry.dist_eq, (U n).apply_symm_apply, dist_comm]

theorem Bounded.mul (h : Bounded U x) (k : Bounded V x) :
    Bounded (fun n => U n * V n) x := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ⟨2*C+2*D, fun N => ?_⟩
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hC N) zero_le_two)
    (mul_le_mul_of_nonneg_left (hD N) zero_le_two))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have ht := dist_triangle (U n (V n x)) (U n x) x
  rw [(U n).isometry.dist_eq] at ht
  have hs : dist (U n (V n x)) x ^ 2 ≤ 2 * dist (U n x) x ^ 2 + 2 * dist (V n x) x ^ 2 :=
    (pow_le_pow_left₀ dist_nonneg ht 2).trans (by
      nlinarith only [sq_nonneg (dist (U n x) x - dist (V n x) x)])
  simpa only [mul_add, mul_left_comm ((2:ℝ)^n) 2] using!
    mul_le_mul_of_nonneg_left hs (pow_nonneg zero_le_two n)

theorem Bounded.right (h : Bounded V x) :
    Bounded (fun n => U n * V n) x ↔ Bounded U x := by
  refine ⟨fun k => ?_, fun k => k.mul h⟩
  simpa only [mul_inv_cancel_right] using k.mul h.inv

def intervals (Q : Flow (Motion E)) (a : ℝ) (n : ℕ) :=
  Q (a * (1 - (1 + ((2:ℝ)^n)⁻¹)))

variable {Q : Flow (Motion E)} {a b : ℝ}

theorem Bounded.neg (ha : Bounded (intervals Q a) x) : Bounded (intervals Q (-a)) x := by
  unfold intervals
  simpa only [intervals, neg_mul, Flow.neg] using ha.inv

theorem Bounded.add (ha : Bounded (intervals Q a) x) (hb : Bounded (intervals Q b) x) :
    Bounded (intervals Q (a+b)) x := by
  unfold intervals
  simpa only [intervals, add_mul, Flow.add] using ha.mul hb

theorem Bounded.multiple (ha : Bounded (intervals Q a) x) (n : ℕ) :
    Bounded (intervals Q (n*a)) x := by
  induction n with
  | zero =>
    unfold intervals
    simpa only [Nat.cast_zero, zero_mul, Flow.zero] using one x
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ih.add ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
end
