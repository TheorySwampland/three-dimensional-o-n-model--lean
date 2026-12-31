module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Cover
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Rescale
import Mathlib.Tactic

/-! An exponential in the finite set of scaled amplitudes pays for all
revisits. The price of a first step can be charged to any upper bound
on the simple routes to the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Finset Sign FixedCenter.Large

variable {I : Type} [DecidableEq I] [Fintype I]

structure Region (A : I → I → ℝ) (E : I → I → Prop) (U T : Finset I)
    (h : ℝ) (x : I → ℝ) (D : ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  nonneg : ∀ i j, 0 ≤ A i j
  edge : ∀ i j, 0 < A i j → E i j
  rows : ∀ i, ∑ j, A i j ≤ D
  bound : 0 ≤ D
  exit : ∀ i ∈ U, ∀ j, E i j → j ∈ U ∨ j ∈ T
  field : 0 < h
  unit : ∀ j, |x j| ≤ 1

def rate (D : ℝ) : ℝ := 2 * (1 + D)

def Envelope (A : I → I → ℝ) (E : I → I → Prop) (U T : Finset I)
    (h : ℝ) (x : I → ℝ) (D : ℝ) (n : ℕ) : Prop :=
  ∀ i ∈ U, ∀ b : ℝ, Covers E U T h x i b →
    ∀ z : ↥U → ℝ, (∀ u, |z u| ≤ 1) →
      first A (fun _ => h) i (vary x z) ≤
        (n+1:ℝ) * b * mass A (fun _ => h) x * Real.exp (rate D * Wick.size z)

variable {A : I → I → ℝ} {E : I → I → Prop} {U T : Finset I}
    {h b D : ℝ} {x : I → ℝ} {n : ℕ} {i j : I} {z : ↥U → ℝ}
    (g : Region A E U T h x D)
include g

omit [DecidableEq I] in
theorem Region.rate_pos : 0 < rate D := mul_pos two_pos (add_pos_of_pos_of_nonneg one_pos g.bound)

omit [DecidableEq I] in
theorem Region.relax (hb : 0 ≤ b) (y : ℝ) (hy : 0 ≤ y) :
    b * y ≤ (n+1:ℝ) * b * y * Real.exp (rate D * Wick.size z) := by
  have hz : 0 ≤ Wick.size z := sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg g.rate_pos.le hz)))
  rw [add_mul,one_mul,add_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem Region.initial : ∃ n, Envelope A E U T h x D n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / h)
  have hh := (div_lt_iff₀ g.field).mp hn
  refine ⟨n,fun i _ b hb z hz => ?_⟩
  have hp := (mass_pos (A := A) (c := fun _ => h) x).le
  have hc : 1 ≤ (n+1:ℝ) * b := by
    refine hh.le.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hb.1 g.field.le
      (by positivity))
  have hs : 0 ≤ Wick.size z := sum_nonneg fun _ _ => abs_nonneg _
  refine (first_le g.symm g.nonneg (fun _ => g.field.le) g.unit hz i).trans ?_
  exact (le_mul_of_one_le_left hp hc).trans (le_mul_of_one_le_right
    (mul_nonneg (zero_le_one.trans hc) hp) (Real.one_le_exp (mul_nonneg g.rate_pos.le hs)))

theorem Region.step_price (hn : Envelope A E U T h x D n) (hi : i ∈ U)
    (hc : Covers E U T h x i b) (hz : ∀ u, |z u| ≤ 1) (hj : E i j) :
    x i ^ 2 * first A (fun _ => h) j (vary x z) ≤
      (n+1:ℝ) * b * mass A (fun _ => h) x * Real.exp (rate D * Wick.size z) := by
  have hb := g.field.le.trans hc.1
  have hp := (mass_pos (A := A) (c := fun _ => h) x).le
  rcases (sq_nonneg (x i)).eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]
    positivity
  rcases g.exit i hi j hj with hu|ht
  · have hk := hn j hu _ (hc.next g.unit hi hj g.field h₀) z hz
    refine (mul_le_mul_of_nonneg_left hk h₀.le).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,mul_left_comm (x i ^ 2),mul_div_cancel₀ b h₀.ne']
  refine (mul_le_mul (hc.last g.unit hi hj ht)
    (first_le g.symm g.nonneg (fun _ => g.field.le) g.unit hz j)
    (first_nonneg g.symm g.nonneg (fun _ => g.field.le) _ _) hb).trans ?_
  exact g.relax hb _ hp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
