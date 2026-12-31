module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel

/-! Sum a squared Wick bound by first exchanging one *labelled* leg.
Cauchy–Schwarz before the spatial sums leaves a square of the two-point
function and avoids counting the cycles of two different matchings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
open QuantumFieldTheory.SpinField.NonGaussian.Dipole (local_charge)

variable {β : ℝ} {I : Type} {n : ℕ}

def bubble (β : ℝ) [Fintype I] (x : I → Site) (u : I → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * u j * (spinTwoPoint (XY.freeState β) (x j - x i))^2

theorem bubble_nonneg [Fintype I] (β : ℝ) (x : I → Site) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ bubble β x u :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hu i) (hu j)) (sq_nonneg _)

namespace Wick

variable (x : I → Site) (u : I → ℝ)

def leg (P : Fin n → I) : XY.Charge Site := ∏ i, XY.evaluation (x (P i))

def weight (u : I → ℝ) (P : Fin n → I) : ℝ := ∏ i, u (P i)

theorem leg_eq (P : Fin n → I) : leg x P = labels (List.ofFn fun i => x (P i)) := by
  rw [leg,labels,List.map_ofFn,Fin.prod_ofFn]
  rfl

theorem leg_succ (P : Fin (n+1) → I) :
    leg x P = XY.evaluation (x (P 0)) * leg x (P ∘ Fin.succ) :=
  Fin.prod_univ_succ _

theorem leg_remove (P : Fin (n+1) → I) (j : Fin (n+1)) :
    leg x P = XY.evaluation (x (P j)) * leg x (P ∘ j.succAbove) :=
  Fin.prod_univ_succAbove _ j

def value (β : ℝ) (x : I → Site) (P N : Fin n → I) : ℝ :=
  readCharge (XY.freeState β) (leg x P / leg x N)

theorem value_nonneg (hβ : 0 ≤ β) (P N : Fin n → I) : 0 ≤ value β x P N :=
  (local_charge _).nonneg hβ

theorem exchange (hβ : 0 ≤ β) (P N : Fin (n+1) → I) :
    value β x P N ≤ ∑ j, value β x (P ∘ Fin.succ) (N ∘ j.succAbove) *
      spinTwoPoint (XY.freeState β) (x (N j) - x (P 0)) := by
  let p := leg x P / leg x N
  have ht := freeState_leg hβ (local_charge p) local_one (x (P 0))
    (List.ofFn fun i : Fin n => x (P i.succ)) (List.ofFn fun i => x (N i)) (by
      unfold p
      rw [div_one,leg_succ,leg_eq x (P ∘ Fin.succ),leg_eq x N]
      rfl)
  rw [readCharge_one,mul_one,legSum,List.map_ofFn,Fin.sum_ofFn] at ht
  refine ht.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have he : p * XY.evaluation (x (N j)) / XY.evaluation (x (P 0)) =
      leg x (P ∘ Fin.succ) / leg x (N ∘ j.succAbove) := by
    unfold p
    rw [leg_succ,leg_remove x N j]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  simp only [Function.comp_apply,one_mul,he,freeState_dipole hβ,value]

theorem square (hβ : 0 ≤ β) (P N : Fin (n+1) → I) :
    value β x P N ^ 2 ≤ (↑(n+1) : ℝ) * ∑ j,
      value β x (P ∘ Fin.succ) (N ∘ j.succAbove) ^ 2 *
        spinTwoPoint (XY.freeState β) (x (N j) - x (P 0)) ^ 2 := by
  refine (pow_le_pow_left₀ (value_nonneg x hβ P N) (exchange x hβ P N) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
  simp only [Finset.card_univ,Fintype.card_fin,mul_pow]

def term (β : ℝ) (x : I → Site) (u : I → ℝ) (P N : Fin n → I) : ℝ :=
  weight u P * weight u N * value β x P N ^ 2

theorem weight_nonneg (hu : ∀ i, 0 ≤ u i) (P : Fin n → I) : 0 ≤ weight u P :=
  Finset.prod_nonneg fun i _ => hu (P i)

theorem term_nonneg (β : ℝ) (hu : ∀ i, 0 ≤ u i) (P N : Fin n → I) :
    0 ≤ term β x u P N :=
  mul_nonneg (mul_nonneg (weight_nonneg u hu P) (weight_nonneg u hu N)) (sq_nonneg _)

theorem step (hβ : 0 ≤ β) (hu : ∀ i, 0 ≤ u i) (P N : Fin (n+1) → I) :
    term β x u P N ≤ (↑(n+1) : ℝ) * ∑ j,
      (u (P 0) * u (N j) * spinTwoPoint (XY.freeState β) (x (N j) - x (P 0)) ^ 2) *
        term β x u (P ∘ Fin.succ) (N ∘ j.succAbove) := by
  refine (mul_le_mul_of_nonneg_left (square x hβ P N)
    (mul_nonneg (weight_nonneg u hu P) (weight_nonneg u hu N))).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : weight u P = u (P 0) * weight u (P ∘ Fin.succ) := Fin.prod_univ_succ _
  have hn : weight u N = u (N j) * weight u (N ∘ j.succAbove) := Fin.prod_univ_succAbove _ j
  rw [hp,hn,term]
  ring

variable [Fintype I]

def total (β : ℝ) (x : I → Site) (u : I → ℝ) (n : ℕ) : ℝ :=
  ∑ P : Fin n → I, ∑ N : Fin n → I, term β x u P N

theorem remove (j : Fin (n+1)) (f : I → I → ℝ)
    (g : (Fin n → I) → (Fin n → I) → ℝ) :
    (∑ P : Fin (n+1) → I, ∑ N : Fin (n+1) → I,
      f (P 0) (N j) * g (P ∘ Fin.succ) (N ∘ j.succAbove)) =
    (∑ a, ∑ b, f a b) * ∑ P, ∑ N, g P N := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp,Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (P : Fin n → I) :
      (∑ N : Fin (n+1) → I, f a (N j) * g P (N ∘ j.succAbove)) =
        (∑ b, f a b) * ∑ N, g P N := by
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n+1) => I) j).sum_comp,Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same]
    have hn : (j.insertNth (α := fun _ => I) b N) ∘ j.succAbove = N :=
      funext fun k => Fin.insertNth_apply_succAbove (α := fun _ => I) j b N k
    rw [hn]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Fin.consEquiv_apply,Fin.cons_zero]
  have hp : (Fin.cons (α := fun _ : Fin (n+1) => I) a P) ∘ Fin.succ = P :=
    funext fun k => Fin.cons_succ ..
  rw [hp,h]

theorem total_succ (hβ : 0 ≤ β) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    total β x u (n+1) ≤ (↑(n+1) : ℝ)^2 * bubble β x u * total β x u n := by
  let f (a b : I) := u a * u b * spinTwoPoint (XY.freeState β) (x b - x a)^2
  let g (P N : Fin n → I) := term β x u P N
  let t (j : Fin (n+1)) (P N : Fin (n+1) → I) :=
    f (P 0) (N j) * g (P ∘ Fin.succ) (N ∘ j.succAbove)
  refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun N _ => step x u hβ hu P N).trans_eq ?_
  change (∑ P, ∑ N, (↑(n+1) : ℝ) * ∑ j, t j P N) = _
  simp_rw [← Finset.mul_sum,show ∀ P, (∑ N, ∑ j, t j P N) = ∑ j, ∑ N, t j P N from
    fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  have he (j : Fin (n+1)) : (∑ P, ∑ N, t j P N) = bubble β x u * total β x u n :=
    remove j f g
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- All orders, with every placement of repeated sites included. -/
theorem bound (hβ : 0 ≤ β) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    total β x u n ≤ (n.factorial : ℝ)^2 * bubble β x u ^ n := by
  induction n with
  | zero =>
    simp [total,term,weight,value,leg,readCharge_one]
  | succ n ih =>
    refine (total_succ x u hβ hu n).trans
      ((mul_le_mul_of_nonneg_left ih (mul_nonneg (sq_nonneg _) (bubble_nonneg β x hu))).trans_eq ?_)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

end Wick

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
