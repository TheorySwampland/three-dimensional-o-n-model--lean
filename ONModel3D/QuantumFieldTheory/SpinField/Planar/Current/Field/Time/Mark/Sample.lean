module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Array
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Sum independently over the negative labels. Removing a distinguished
label factors its sum exactly, even when several positions coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (Charge evaluation)
open NonGaussian.Bridge.Arm
open Twist.Row.Label.Moment (total total_zero total_succ)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    (D : Finset Site) (P : Site → V)

/-- Unnormalized sum, with replacement, of the negative ordinary legs. -/
def sample (k : ℕ) (p : Charge V) :=
  total D P k (fun Z => R.read (p / labels Z))

theorem sample_nonneg (k : ℕ) (p : Charge V) : 0 ≤ sample R D P k p :=
  Finset.sum_nonneg fun _ _ => R.read_nonneg _

theorem sample_zero (p : Charge V) : sample R D P 0 p = R.read p := by
  rw [sample,total_zero,labels_nil,div_one]

theorem sample_succ (k : ℕ) (p : Charge V) :
    sample R D P (k+1) p = ∑ y : ↥D, sample R D P k (p / evaluation (P y)) := by
  simp only [sample,total_succ,← Finset.sum_coe_sort D,labels_cons,div_div]

theorem sample_one (p : Charge V) :
    sample R D P 1 p = ∑ y : ↥D, R.read (p / evaluation (P y)) := by
  simp only [sample_succ,sample_zero]

omit [Fintype V] [Fintype E] in
theorem total_add (k : ℕ) (F G : List V → ℝ) :
    total D P k (fun Z => F Z + G Z) = total D P k F + total D P k G :=
  Finset.sum_add_distrib

omit [Fintype V] [Fintype E] in
theorem total_mul (k : ℕ) (a : ℝ) (F : List V → ℝ) :
    total D P k (fun Z => a * F Z) = a * total D P k F :=
  (Finset.mul_sum ..).symm

omit [Fintype V] [Fintype E] in
theorem total_legs (k : ℕ) (X : List V) (F : V → List V → ℝ) :
    total D P k (fun Z => legSum X (fun x => F x Z)) =
      legSum X (fun x => total D P k (F x)) := by
  induction X with
  | nil => simp [total]
  | cons x X h => simp only [legSum_cons,total_add,h]

theorem sample_remove (k : ℕ) (p : Charge V) (A : V → ℝ) :
    total D P (k+1) (fun Z => legSum Z (fun y =>
      A y * R.read (p * evaluation y / labels Z))) =
      ((k:ℝ)+1) * (∑ y : ↥D, A (P y)) * sample R D P k p := by
  have he (p : Charge V) (x : V) (Z : List V) :
      legSum (x :: Z) (fun y => A y * R.read (p * evaluation y / labels (x :: Z))) =
        A x * R.read (p / labels Z) +
          legSum Z (fun y => A y * R.read (p / evaluation x * evaluation y / labels Z)) := by
    have hc : p * evaluation x / (evaluation x * labels Z) = p / labels Z := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul,ofMul_div]
      abel
    rw [legSum_cons,labels_cons,hc]
    refine congrArg (_ + ·) (legSum_congr fun y _ => ?_)
    rw [div_mul_eq_mul_div,div_div]
  induction k generalizing p with
  | zero =>
    simp only [total_succ,total_zero,he,legSum_nil,add_zero,← Finset.sum_coe_sort D,
      Nat.cast_zero,zero_add,one_mul,sample_zero,labels_nil,div_one,Finset.sum_mul]
  | succ k ih =>
    rw [total_succ,← Finset.sum_coe_sort D]
    simp only [he,total_add,total_mul,ih,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,Nat.cast_succ]
    rw [← sample_succ]
    unfold sample
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end
