module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Thin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large likelihood contrast of the inner table is charged to the
exceptional rings and to the two rejected samples. Its threshold only
divides this cost once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Meet
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The marginal pair of the inner table. -/
def innerPair (p q : X → Y → ℝ) (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y) : Pair where
  Ω := X
  atoms := univ
  p x := ∑ y, p x y
  q x := ∑ y, q x y
  left x _ := sum_nonneg fun y _ => hp x y
  right x _ := sum_nonneg fun y _ => hq x y

/-- Inner tables whose first law exceeds the second by a contrast. -/
def excess (p q : X → Y → ℝ) (t : ℝ) : Finset X :=
  univ.filter fun x => t < contrast (∑ y, p x y) (∑ y, q x y)

theorem exp_half {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Real.exp (t/2) ≤ 1+t := by
  have h₁ : 1 - t/2 ≤ Real.exp (-(t/2)) := by
    have := Real.add_one_le_exp (-(t/2))
    linarith only [this]
  have h₂ : 0 < 1-t/2 := by linarith only [ht']
  rw [Real.exp_neg] at h₁
  have h₃ := (le_inv_comm₀ h₂ (Real.exp_pos _)).mp h₁
  refine h₃.trans ?_
  rw [inv_le_iff_one_le_mul₀ h₂]
  nlinarith only [ht,ht']

theorem excess_mass {p q : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    {U V : X → Y → Prop} {η θ t : ℝ} (h : Swaps p q U V η) (O : Finset Y)
    (hO : ∀ y, y ∉ O → ∑ x, p x y ≤ Real.exp θ * ∑ x, q x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : θ+η ≤ t/2) :
    ∑ x ∈ excess p q t, ((∑ y, p x y) + ∑ y, q x y)/2 ≤
      t⁻¹ * (∑ x ∈ excess p q t, ∑ y ∈ O, p x y +
        (Real.exp θ * ∑ y, ∑ x with ¬ V x y, q x y + ∑ y, ∑ x with ¬ U x y, p x y)) := by
  let Γ := excess p q t
  let a := ∑ x ∈ Γ, ∑ y, p x y
  let b := ∑ x ∈ Γ, ∑ y, q x y
  let E := ∑ x ∈ Γ, ∑ y ∈ O, p x y +
    (Real.exp θ * ∑ y, ∑ x with ¬ V x y, q x y + ∑ y, ∑ x with ¬ U x y, p x y)
  have hb : 0 ≤ b := sum_nonneg fun x _ => sum_nonneg fun y _ => hq x y
  have hab : (1+t)*b ≤ (1-t)*a := by
    unfold a b
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hc := (mem_filter.mp hx).2
    have h₁ : 0 ≤ ∑ y, p x y := sum_nonneg fun y _ => hp x y
    have h₂ : 0 ≤ ∑ y, q x y := sum_nonneg fun y _ => hq x y
    unfold contrast at hc
    rcases (add_nonneg h₁ h₂).eq_or_lt with h₀ | h₀
    · rw [← h₀,div_zero] at hc
      exact False.elim (hc.not_gt ht)
    rw [lt_div_iff₀ h₀] at hc
    linarith only [hc]
  have hmain : a ≤ Real.exp (θ+η) * b + E := by
    have := swap hp hq h O hO Γ
    unfold E
    linarith only [this]
  have he : Real.exp (θ+η) ≤ 1+t := (Real.exp_le_exp.mpr hs).trans (exp_half ht.le ht')
  have h₁ : t*a ≤ E := by
    have := mul_le_mul_of_nonneg_right he hb
    linarith only [this,hab,hmain]
  have h₂ : b ≤ a := by
    have ha : 0 ≤ a := sum_nonneg fun x _ => sum_nonneg fun y _ => hp x y
    nlinarith only [hab,ha,hb,ht]
  have h₃ : ∑ x ∈ Γ, ((∑ y, p x y) + ∑ y, q x y)/2 = (a+b)/2 := by
    rw [← sum_div,sum_add_distrib]
  change ∑ x ∈ Γ, ((∑ y, p x y) + ∑ y, q x y)/2 ≤ t⁻¹*E
  rw [h₃,inv_mul_eq_div,le_div_iff₀ ht]
  nlinarith only [h₁,h₂,ht]

/-- The bad mass of the inner table has a one-sided cost for each
sign of the contrast. -/
theorem badMass_inner {p q : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y)
    {t A B : ℝ}
    (hA : ∑ x ∈ excess p q t, ((∑ y, p x y) + ∑ y, q x y)/2 ≤ A)
    (hB : ∑ x ∈ excess q p t, ((∑ y, q x y) + ∑ y, p x y)/2 ≤ B) :
    badMass (innerPair p q hp hq) t ≤ A+B := by
  have hs : (univ : Finset X).filter (fun x => t < |contrast (∑ y, p x y) (∑ y, q x y)|) ⊆
      excess p q t ∪ excess q p t := by
    intro x hx
    have hc := (mem_filter.mp hx).2
    rw [mem_union]
    rcases lt_abs.mp hc with h | h
    · exact .inl (mem_filter.mpr ⟨mem_univ x,h⟩)
    refine .inr (mem_filter.mpr ⟨mem_univ x,?_⟩)
    have he : contrast (∑ y, q x y) (∑ y, p x y) = -contrast (∑ y, p x y) (∑ y, q x y) := by
      unfold contrast
      rw [← neg_div,neg_sub,add_comm]
    rwa [he]
  have hn (x : X) : 0 ≤ ((∑ y, p x y) + ∑ y, q x y)/2 :=
    div_nonneg (add_nonneg (sum_nonneg fun y _ => hp x y) (sum_nonneg fun y _ => hq x y)) zero_le_two
  refine (sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hn x).trans ?_
  have hu := sum_union_inter (s₁ := excess p q t) (s₂ := excess q p t)
    (f := fun x => ((∑ y, p x y) + ∑ y, q x y)/2)
  have hi : 0 ≤ ∑ x ∈ excess p q t ∩ excess q p t, ((∑ y, p x y) + ∑ y, q x y)/2 :=
    sum_nonneg fun x _ => hn x
  have hB' : ∑ x ∈ excess q p t, ((∑ y, p x y) + ∑ y, q x y)/2 ≤ B := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) hB
    rw [add_comm]
  linarith only [hu,hi,hA,hB']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
