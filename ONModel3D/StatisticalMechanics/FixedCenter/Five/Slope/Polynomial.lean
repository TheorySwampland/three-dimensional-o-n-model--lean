module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Markov
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Interval
import Mathlib.Tactic.Positivity

/-! Simultaneous polynomial approximation of values and first derivatives.
Only a first derivative is needed in the interval version of the slope bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Polynomial Set

local notation "U" => Set.Icc (0 : ℝ) 1

/-- A polynomial with a common uniform error in value and derivative. -/
def Approx (K : ℕ) (ε : ℝ) (f f' : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ K ∧
    ∀ x ∈ U, |f x - P.eval x| ≤ ε ∧ |f' x - P.derivative.eval x| ≤ ε

namespace Approx

variable {f f' g g' : ℝ → ℝ} {K N : ℕ} {ε η B : ℝ}

theorem mono (h : Approx K ε f f') (hk : K ≤ N) (he : ε ≤ η) : Approx N η f f' := by
  obtain ⟨P,hp,he'⟩ := h
  exact ⟨P,hp.trans hk,fun x hx => ⟨(he' x hx).1.trans he, (he' x hx).2.trans he⟩⟩

theorem exact_poly (P : ℝ[X]) (hP : P.natDegree ≤ K) :
    Approx K 0 (fun x => P.eval x) (fun x => P.derivative.eval x) :=
  ⟨P,hP,fun _ _ => by simp⟩

theorem scale (h : Approx K ε f f') (c : ℝ) :
    Approx K (|c| * ε) (fun x => c * f x) (fun x => c * f' x) := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨C c * P, (natDegree_C_mul_le _ _).trans hp, fun x hx => ?_⟩
  rw [derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C, ← mul_sub, ← mul_sub, abs_mul, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (he x hx).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (he x hx).2 (abs_nonneg _)⟩

theorem sub (h : Approx K ε f f') (k : Approx K η g g') :
    Approx K (ε + η) (fun x => f x - g x) (fun x => f' x - g' x) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,hq,ha⟩ := k
  refine ⟨P-Q, (natDegree_sub_le P Q).trans (max_le hp hq), fun x hx => ?_⟩
  rw [map_sub, eval_sub, eval_sub, sub_sub_sub_comm, sub_sub_sub_comm (f' x)]
  exact ⟨(abs_sub _ _).trans (add_le_add (he x hx).1 (ha x hx).1),
    (abs_sub _ _).trans (add_le_add (he x hx).2 (ha x hx).2)⟩

theorem reflect (h : Approx K ε f f') :
    Approx K ε (fun x => f (1-x)) (fun x => -f' (1-x)) := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨P.comp (C (-1) * X + C 1), (degree_affine _ _ _).trans hp, fun x hx => ?_⟩
  have hx' : 1-x ∈ U := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  rw [derivative_comp, derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one,
    add_zero, eval_mul, eval_C, eval_comp, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C,
    show (-1 : ℝ) * x + 1 = 1-x by ring, neg_one_mul, neg_sub_neg, abs_sub_comm (P.derivative.eval (1-x))]
  exact he (1-x) hx'

theorem product_error {a b p q : ℝ} (hb : 0 ≤ B) (he : ε ≤ B)
    (ha : |a| ≤ B) (hc : |b| ≤ B) (hp : |a-p| ≤ ε) (hq : |b-q| ≤ ε) :
    |a*b - p*q| ≤ 3 * B * ε := by
  have hu : |q| ≤ 2*B := by
    linarith only [abs_sub_abs_le_abs_sub q b, abs_sub_comm q b, hc, hq, he]
  rw [show a*b - p*q = a*(b-q) + (a-p)*q by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul ha hq (abs_nonneg _) hb)
    (mul_le_mul hp hu (abs_nonneg _) ((abs_nonneg _).trans hp))).trans_eq (by ring)

theorem mul (h : Approx K ε f f') (k : Approx K ε g g') (hB : 0 ≤ B) (he : ε ≤ B)
    (hf : ∀ x ∈ U, |f x| ≤ B ∧ |f' x| ≤ B)
    (hg : ∀ x ∈ U, |g x| ≤ B ∧ |g' x| ≤ B) :
    Approx (K+K) (6 * B * ε) (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) := by
  obtain ⟨P,hp,heP⟩ := h
  obtain ⟨Q,hq,heQ⟩ := k
  refine ⟨P*Q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun x hx => ?_⟩
  rw [eval_mul, derivative_mul, eval_add, eval_mul, eval_mul]
  have h1 := product_error hB he (hf x hx).1 (hg x hx).1 (heP x hx).1 (heQ x hx).1
  have h2 := product_error hB he (hf x hx).2 (hg x hx).1 (heP x hx).2 (heQ x hx).1
  have h3 := product_error hB he (hf x hx).1 (hg x hx).2 (heP x hx).1 (heQ x hx).2
  constructor
  · linarith only [h1, abs_nonneg (f x * g x - P.eval x * Q.eval x)]
  · rw [add_sub_add_comm]
    exact ((abs_add_le _ _).trans (add_le_add h2 h3)).trans_eq (by ring)

theorem deriv_bound (h : Approx K ε f f') (hB : 0 < B + ε)
    (hf : ∀ x ∈ U, |f x| ≤ B) {x : ℝ} (hx : x ∈ U) :
    |f' x| ≤ 4 * (K : ℝ) ^ 2 * (B + ε) + ε := by
  obtain ⟨P,hp,he⟩ := h
  have hm : ∀ y ∈ U, |P.eval y| ≤ B + ε := by
    intro y hy
    linarith only [abs_sub_abs_le_abs_sub (P.eval y) (f y), abs_sub_comm (P.eval y) (f y),
      hf y hy, (he y hy).1]
  linarith only [markov hp hB hm hx, (he x hx).2, abs_sub_abs_le_abs_sub (f' x) (P.derivative.eval x)]

end Approx

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
