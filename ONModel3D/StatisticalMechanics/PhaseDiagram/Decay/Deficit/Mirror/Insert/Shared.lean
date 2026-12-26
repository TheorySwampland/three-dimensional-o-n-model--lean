module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Split
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The two terms of the interpolation identity retain the same one-label gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

variable {R : Rule ι α} {J : Finset ι} {b : ℝ}

variable {K : (ι → α) → ℝ}

theorem integral_add (F G : (ι → α) → ℝ) :
    integral U q s z (fun y => F y + G y) = integral U q s z F + integral U q s z G := by
  simp only [integral, mul_add, sum_add_distrib]

theorem integral_step (hi : i ∉ s) :
    integral U q (insert i s) z F = integral U q s z (contract U i (q i) F) := by
  rw [integrate hi, update_eq_self]

theorem one_step (hi : i ∉ s) (hK : ∀ z x, K (update z i x) = K z) :
    integral R.nodes R.weight (insert i s) z (fun y => F y * K y) =
      integral R.nodes R.weight s z (fun y => contract R.nodes i (R.weight i) F y * K y) := by
  rw [integral_step hi]
  refine integral_congr fun y => ?_
  rw [contract, contract, sum_mul]
  exact sum_congr rfl fun x _ => by rw [set, set, hK, mul_assoc]

variable [DecidableEq α] {P : α → α → ℝ}

theorem Split.two_step (h : Split R i P) (hi : i ∉ s) (hK : ∀ z x, K (update z i x) = K z) :
    integral R.nodes R.weight (insert i s) z (fun y => F y * G y * K y) =
      ∑ x ∈ R.nodes i, R.weight i x *
        (integral R.nodes R.weight s z (fun y => residual R i P F x y * set i x G y * K y) +
          ∑ a ∈ R.nodes i, P x a *
            integral R.nodes R.weight s z (fun y => set i a F y * residual R i P G x y * K y)) := by
  rw [integral_step hi]
  have he (y) : contract R.nodes i (R.weight i) (fun y => F y * G y * K y) y =
      ∑ x ∈ R.nodes i, R.weight i x *
        (residual R i P F x y * set i x G y * K y +
          ∑ a ∈ R.nodes i, P x a * (set i a F y * residual R i P G x y * K y)) := by
    refine Eq.trans ?_ (h.decompose F G y (K y))
    exact sum_congr rfl fun x _ => by simp only [set, hK]
  rw [funext he, integral_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_mul, integral_add, integral_sum]
  exact congrArg (R.weight i x * ·) (congrArg (_ + ·)
    (sum_congr rfl fun a _ => integral_mul _ _))

theorem Split.two_le (h : Split R i P) (hi : i ∉ s) (hK : ∀ z x, K (update z i x) = K z)
    (hb : 0 ≤ b)
    (hf : ∀ x ∈ R.nodes i,
      |integral R.nodes R.weight s z (fun y => residual R i P F x y * set i x G y * K y)| ≤ b)
    (hg : ∀ x ∈ R.nodes i, ∀ a ∈ R.nodes i,
      |integral R.nodes R.weight s z (fun y => set i a F y * residual R i P G x y * K y)| ≤ b) :
    |integral R.nodes R.weight (insert i s) z (fun y => F y * G y * K y)| ≤ R.fee i * b := by
  rw [h.two_step hi hK]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h.bound hb))
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [abs_mul, mul_assoc, add_mul, one_mul, sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hf x hx)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)))) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg x hx y hy) (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
