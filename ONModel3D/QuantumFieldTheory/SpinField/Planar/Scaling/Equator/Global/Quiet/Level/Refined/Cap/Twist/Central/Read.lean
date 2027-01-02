module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central pairing is estimated by the same vector as the bounded tests. Its error depends on the rate of preparation, not on the norm of any particular preparing operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

theorem Point.read (p : Point M Ω F A P m k x)
    (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hf : Fast.Test M Ω F P m) (hp : 0 ≤ P) (hA : 1 ≤ A)
    (hk : 1 ≤ k) (hm : 2*(m:ℝ) ≤ k)
    (hz : ⟪Ω,z⟫_ℂ = 0) (ht : Prepared M.commutant Ω z A) :
    ‖⟪x,z⟫_ℂ - 2 * Echo.value F Ω z‖ ≤ fee A P m k * exp (-k) := by
  have h (n : ℕ) : ∃ Y, Trial M Ω z A (k+n) Y := by
    obtain ⟨Y,h₁,h₂,h₃⟩ := ht _ (hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
    exact ⟨Y,h₁,h₂,h₃⟩
  choose X hx using h
  have he := tail u v hΩ hf hp hA hk hm hx (value_limit hΩ hf hA hk hz ht hx)
  have h₀ := hx 0
  rw [Nat.cast_zero,add_zero] at h₀
  rw [norm_sub_rev] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (2 * Echo.value F Ω (X 0 Ω)) _).trans ?_
  refine (add_le_add (h₀.read p hA hk) he).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [fee_le hA hp hk m]) (exp_pos _).le

theorem Point.self (p : Point M Ω F A P m k x) (hf : Affine M Ω F)
    (hp : 0 ≤ P) (hA : 1 ≤ A) (hk : 1 ≤ k) (hy : Y ∈ M.commutant) (hs : star Y = Y) :
    ‖⟪Y Ω,x⟫_ℂ - (response F Ω (Y Ω) : ℂ)‖ ≤ fee A P m k * exp (-k) * ‖Y‖ := by
  have he := p.tests _ hy
  rw [self_value hf hy hs,← Complex.norm_conj, map_sub,inner_conj_symm,Complex.conj_ofReal] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hh := (norm_nonneg _).trans p.norm
  exact mul_le_mul (by linarith only [fee_le hA hp hk m,hh])
    (exp_le_exp.mpr (neg_le_neg (accuracy_ge hA hk))) (exp_pos _).le
    (by linarith only [fee_le hA hp hk m,hh])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
