module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Exchange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The two odd moments normalized by the same vacuum. Only the
interior labels must have full radius. The weak endpoints and the
auxiliary endpoints are allowed to coincide within each pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian.Bridge Chain Sector Arm
open Occupation (unit counts sum_unit charge_counts charge_unit)
open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E]
    (G : Graph I E) (q : I → ℝ) (y v : I)

def bill (X Y W N : List I) :=
  Real.sqrt (q y) * Real.sqrt (q v) *
    fourier G.charge (G.weaken q) (source X Y W N y v)

theorem bill_nonneg (X Y W N : List I) : 0 ≤ bill G q y v X Y W N :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fourier_nonneg _ (G.weaken_nonneg q) _)

theorem bill_comm (X Y W N : List I) :
    bill G q y v X Y W N = bill G q v y X Y W N := by
  rw [bill,bill,source,source,mul_comm (Real.sqrt (q y)),mul_comm (evaluation y)]

variable [DecidableEq I] {q} {B : ℝ} {L : List I}

private theorem scalar (i : I) : ratePower (Real.sqrt ∘ q) (unit i) = Real.sqrt (q i) := by
  simp [unit, ratePower_single]

theorem odd_bridge (hq : 0 ≤ q) (hu : q ≤ 1)
    (ho : Odd L.length) (hl : ∀ x ∈ L, q x = 1) (hB : 0 ≤ B)
    (h : ∀ X Y, L.Perm (X++Y) → X.length = Y.length+1 → bill G q y v X Y [] [] ≤ B) :
    see G q y v (marks q L) ≤ B := by
  suffices see G q y v (fun r => marks q L r * residual G r 0 0) ≤ B by
    simpa only [residual_zero, mul_one] using this
  refine odd_background G y v L 0 0 hq hu rfl ho hl hB ?_
  intro X Y hxy he
  have h₀ (x) (hx : x ∈ X++Y) := hl x (hxy.mem_iff.mpr hx)
  have hx := Marked.unit_product X (fun x hx => h₀ x (List.mem_append_left _ hx))
  have hy := Marked.unit_product Y (fun y hy => h₀ y (List.mem_append_right _ hy))
  refine le_trans (le_of_eq ?_) (h X Y hxy he)
  rw [residual_comm, residual_eq, bill, source]
  simp only [zero_add, ratePower_add, hx, hy, scalar, one_mul, mul_one, monomial_mul,
    charge_unit, charge_counts, labels_nil, mul_comm (Real.sqrt (q v)) (Real.sqrt (q y))]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

theorem odd_attach (a b : I) (hq : 0 ≤ q) (hu : q ≤ 1) (ha : q a = 1) (hb : q b = 1)
    (ho : Odd L.length) (hl : ∀ x ∈ L, q x = 1) (hB : 0 ≤ B)
    (h : ∀ X Y, L.Perm (X++Y) → X.length = Y.length+1 → bill G q y v X Y [b] [a] ≤ B) :
    attach G q y v a b (marks q L) ≤ B := by
  suffices see G q y a (fun r => marks q L r * residual G r (unit v) (unit b)) ≤ B by
    simpa only [unit, residual_single, attach] using this
  refine odd_background G y a L (unit v) (unit b) hq hu (by rw [sum_unit, sum_unit]) ho hl hB ?_
  intro X Y hxy he
  have h₀ (x) (hx : x ∈ X++Y) := hl x (hxy.mem_iff.mpr hx)
  have hx := Marked.unit_product X (fun x hx => h₀ x (List.mem_append_left _ hx))
  have hy := Marked.unit_product Y (fun y hy => h₀ y (List.mem_append_right _ hy))
  refine le_trans (le_of_eq ?_) (h X Y hxy he)
  rw [residual_comm, residual_eq, bill, source]
  simp only [ratePower_add, hx, hy, scalar, ha, hb, Real.sqrt_one, one_mul, mul_one,
    monomial_mul, charge_unit, charge_counts, labels_cons, labels_nil,
    mul_comm (Real.sqrt (q v)) (Real.sqrt (q y))]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
