module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Bound

/-! The geometric decay and the finite edit budget are propagated
simultaneously. The latter pays once per unit of elapsed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget

open Finset
open scoped Classical

variable {I A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M N : ℕ} {Ω : Type*} {Z : Tests Ω A E m} {ρ B K : ℝ}
    {R : Finset I} {f : I → ℕ} {g : I → ℝ}

structure Ledger (Z : Tests Ω A E m) (r : ℕ) (ρ B K : ℝ)
    (R : Finset I) (f : I → ℕ) (g : I → ℝ) (M N : ℕ) : Prop where
  unit : 1 ≤ K
  base : 1 ≤ ρ
  limit : 1 ≤ B
  price : ∀ i, 0 ≤ g i
  margin : M ≤ N
  bounded : ∀ i ∈ R, f i ≤ M
  gap : ∀ a c, Span f M N a c ∅ → Margin f N R a c ∅ → Bounded Z r ρ B a c K
  batch : ∀ a c (s : Finset I), s.Nonempty → Span f M N a c s → Margin f N R a c s →
    c ≤ a+s.card+(N-M)+1 → Bounded Z r ρ B a c (K^s.card * ∏ i ∈ s, g i)

namespace Ledger

variable (h : Ledger Z r ρ B K R f g M N)

private theorem inflate {n : ℕ} (hn : 0 < n) (hk : 1 ≤ K) {z : ℝ} (hz : 0 ≤ z) :
    K*(K^n*z)*K ≤ (K^3)^n*z := by
  have hx := pow_le_pow_right₀ hk (show 1+n+1 ≤ 3*n by omega)
  rw [pow_add,pow_add,pow_one,pow_mul] at hx
  exact (by rw [show K*(K^n*z)*K = K*K^n*K*z by ring]
            exact mul_le_mul_of_nonneg_right hx hz)

include h

theorem attach {a c : ℕ} {s : Finset I} (h₀ : Divide f M N a c s)
    (he : Margin f N R a c s) :
    Bounded Z r ρ B a c ((K^3)^s.card * ∏ i ∈ s, g i) := by
  have hk := zero_le_one.trans h.unit
  induction h₀ with
  | @batch a l u c s hs hl hm hr hn =>
    have ha := hl.union hm (z := s) (by simp) h.margin
    obtain ⟨h₁,h₂⟩ := he.split ha hr (by simp) h.margin
    obtain ⟨h₃,h₄⟩ := h₁.split hl hm (by simp) h.margin
    have hg := prod_nonneg (s := s) fun i _ => h.price i
    exact (((h.gap a l hl h₃).follow (h.batch l u s hs hm h₄ hn)
      h.limit hl.mono hm.mono (mul_nonneg (pow_nonneg hk _) hg)).follow (h.gap u c hr h₂) h.limit ha.mono hr.mono hk).mono h.base
        (inflate (card_pos.mpr hs) h.unit hg)
  | @split a b c s t z hu hd hs ht ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := he.split (hs.span h.margin) (ht.span h.margin) hu h.margin
    have hz : z = s ∪ t := Finset.ext fun i => (hu i).trans mem_union.symm
    rw [hz,card_union_of_disjoint hd,prod_union hd,pow_add,mul_mul_mul_comm]
    exact (ih₁ h₁).follow (ih₂ h₂) h.limit (hs.span h.margin).mono (ht.span h.margin).mono (mul_nonneg (by positivity)
      (prod_nonneg fun i _ => h.price i))

theorem total : Bounded Z r ρ B 0 N ((K^3)^(R.card+1) * ∏ i ∈ R, g i) := by
  have hs : Span f M N 0 N R :=
    ⟨.inl (Nat.zero_le _),.inr rfl,Nat.zero_le _,fun _ _ => Nat.zero_le _,fun _ _ => .inr rfl⟩
  have hz := Margin.full f R N
  rcases R.eq_empty_or_nonempty with he|he
  · subst R
    rw [card_empty,zero_add,pow_one,prod_empty,mul_one]
    exact (h.gap 0 N hs hz).mono h.base (by
      simpa using pow_le_pow_right₀ h.unit (show 1 ≤ 3 by decide))
  have h₁ := h.attach (Divide.make h.margin h.bounded he hs) hz
  exact h₁.mono h.base (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ h.unit) (Nat.le_succ _)) (prod_nonneg fun i _ => h.price i))

end Ledger
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget
end
