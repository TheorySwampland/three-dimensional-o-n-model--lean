module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare two laws given a common outer ring. Independent samples
of the two inner tables may be exchanged at a small logarithmic cost.
No overlap of the two conditional laws is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The inner tables of two good samples over one ring can be
exchanged with logarithmic cost at most the given number. -/
def Swaps (p q : X → Y → ℝ) (U V : X → Y → Prop) (η : ℝ) : Prop :=
  ∀ y x x', U x y → V x' y → p x y * q x' y ≤ Real.exp η * (q x y * p x' y)

private theorem ring_step {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    {U V : X → Prop} {η θ : ℝ}
    (h : ∀ x x', U x → V x' → p x * q x' ≤ Real.exp η * (q x * p x'))
    (hθ : ∑ x, p x ≤ Real.exp θ * ∑ x, q x) (Γ : Finset X) :
    ∑ x ∈ Γ, p x ≤ Real.exp (θ+η) * ∑ x ∈ Γ, q x +
      (Real.exp θ * ∑ x with ¬ V x, q x + ∑ x with ¬ U x, p x) := by
  let P := ∑ x, p x
  let R := ∑ x, q x
  let a := ∑ x ∈ Γ with U x, p x
  let b := ∑ x with V x, q x
  let c := ∑ x with ¬ V x, q x
  let g := ∑ x ∈ Γ, q x
  have hR : 0 ≤ R := sum_nonneg fun x _ => hq x
  have hc : 0 ≤ c := sum_nonneg fun x _ => hq x
  have hg : 0 ≤ g := sum_nonneg fun x _ => hq x
  have ha : 0 ≤ a := sum_nonneg fun x _ => hp x
  have hsplit : b + c = R := sum_filter_add_sum_filter_not _ _ _
  have haP : a ≤ P := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp x
  have hΓ : ∑ x ∈ Γ, p x ≤ a + ∑ x with ¬ U x, p x := by
    rw [← sum_filter_add_sum_filter_not Γ U]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hp x)
    exact fun x hx => mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩
  have hab : a*b ≤ Real.exp η * (g*P) := by
    have h₁ : a*b ≤ ∑ x ∈ Γ with U x, ∑ x' with V x', Real.exp η * (q x * p x') := by
      unfold a b
      rw [sum_mul_sum]
      exact sum_le_sum fun x hx => sum_le_sum fun x' hx' =>
        h x x' (mem_filter.mp hx).2 (mem_filter.mp hx').2
    refine h₁.trans ?_
    simp only [← mul_sum,← sum_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sum_nonneg fun x _ => hp x) hg)
      (Real.exp_nonneg η)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hq x
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp x
  suffices hh : a ≤ Real.exp (θ+η)*g + Real.exp θ*c by
    linarith only [hh,hΓ]
  rcases hR.eq_or_lt with h₀ | h₀
  · have hP : a ≤ 0 := by
      refine haP.trans (hθ.trans_eq ?_)
      change Real.exp θ * R = 0
      rw [← h₀,mul_zero]
    exact hP.trans (by positivity)
  refine le_of_mul_le_mul_right ?_ h₀
  have h₁ : a*c ≤ Real.exp θ*R*c := mul_le_mul_of_nonneg_right (haP.trans hθ) hc
  have h₂ : Real.exp η*(g*P) ≤ Real.exp η*(g*(Real.exp θ*R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hg) (Real.exp_nonneg η)
  rw [Real.exp_add]
  calc
    _ = a*b + a*c := by rw [← hsplit]; ring
    _ ≤ Real.exp η*(g*(Real.exp θ*R)) + Real.exp θ*R*c := add_le_add (hab.trans h₂) h₁
    _ = _ := by ring

theorem swap {p q : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    {U V : X → Y → Prop} {η θ : ℝ} (h : Swaps p q U V η) (O : Finset Y)
    (hO : ∀ y, y ∉ O → ∑ x, p x y ≤ Real.exp θ * ∑ x, q x y) (Γ : Finset X) :
    ∑ x ∈ Γ, ∑ y, p x y ≤ Real.exp (θ+η) * ∑ x ∈ Γ, ∑ y, q x y +
      ∑ x ∈ Γ, ∑ y ∈ O, p x y +
      (Real.exp θ * ∑ y, ∑ x with ¬ V x y, q x y + ∑ y, ∑ x with ¬ U x y, p x y) := by
  have hrow (y : Y) : ∑ x ∈ Γ, p x y ≤ Real.exp (θ+η) * ∑ x ∈ Γ, q x y +
      (if y ∈ O then ∑ x ∈ Γ, p x y else 0) +
      (Real.exp θ * ∑ x with ¬ V x y, q x y + ∑ x with ¬ U x y, p x y) := by
    have h₀ : 0 ≤ ∑ x ∈ Γ, q x y := sum_nonneg fun x _ => hq x y
    have h₁ : 0 ≤ ∑ x with ¬ V x y, q x y := sum_nonneg fun x _ => hq x y
    have h₂ : 0 ≤ ∑ x with ¬ U x y, p x y := sum_nonneg fun x _ => hp x y
    by_cases hy : y ∈ O
    · rw [ite_eq_left hy]
      have : 0 ≤ Real.exp (θ+η) * ∑ x ∈ Γ, q x y := by positivity
      have : 0 ≤ Real.exp θ * ∑ x with ¬ V x y, q x y := by positivity
      linarith
    rw [ite_eq_right hy,add_zero]
    exact ring_step (fun x => hp x y) (fun x => hq x y) (h y) (hO y hy) Γ
  rw [sum_comm]
  refine (sum_le_sum fun y _ => hrow y).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_ite_mem,univ_inter,sum_comm (s := O),sum_comm (s := univ) (t := Γ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
