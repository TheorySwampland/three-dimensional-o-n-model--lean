module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Alternate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A terminal discrepancy measured on the actual law stays exponentially small after the complete low-row expansion. No signed term is estimated before its volume is attached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open PowerSeries WordJet
open Real (exp)
open Relay (System)

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {ρ γ σ u : ℝ}

theorem sweep_small (hρ : 0 < ρ) (hρ' : ρ < 1) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hu : 0 < u) :
    ∃ c > (0:ℝ), ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ (S : System Ω κ) (B R : ℝ) (O X : Ω → Direction) (n k j : ℕ)
      {F A L : ℝ}, 0 ≤ F → 0 ≤ A → 0 ≤ L → u * j ≤ n →
      |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ F * ρ^n →
      (∀ i < n, ∀ b h, h ≤ k → |coeff h (S.term B O i n b)| ≤ A * ρ^(n-i)) →
      (∀ i < n, ∀ b h, h ≤ k →
        |coeff h (S.term B O i n b)| ≤ A * exp (γ * ((n-i:ℕ):ℝ) - σ * j)) →
      (∀ i < n, ∀ b h, h ≤ k → |coeff h (S.column B R X i b)| ≤ L) →
      |coeff k (observed S B R O X n)| ≤
        (F + Fintype.card κ * (k+1 : ℝ) * (A * L) * (1-q)⁻¹) * exp (-c * j) := by
  obtain ⟨c,hc,q,hq,hq',h₁,h₂⟩ := interpolate hρ hρ' hγ hσ hu
  refine ⟨c,hc,q,hq,hq',?_⟩
  intro S B R O X n k j F A L hF hA hL hn hf hp hs hl
  have he := hf.trans (mul_le_mul_of_nonneg_left (h₁ j n hn) hF)
  have ht i hi b h hh := h₂ j (n-i) hA (hp i hi b h hh) (hs i hi b h hh)
  refine (sweep_all S B R O X n k hq.le hq' (mul_nonneg hA (Real.exp_pos _).le) hL he ht hl).trans_eq ?_
  ring

theorem small_payment {F A L C c ε : ℝ} {j : ℕ} (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hc : 4*ε ≤ c) :
    (F * exp (ε*j) + C * (A * exp (ε*j) * (L * exp (ε*j)))) * exp (-c*j) ≤
      (F + C*(A*L)) * exp (-(c/2)*j) := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  calc
    _ = F * exp (ε*j - c*j) + C*(A*L)*exp ((2*ε)*j - c*j) := by
      rw [sub_eq_add_neg,sub_eq_add_neg,neg_mul,show 2*ε*(j:ℝ)=ε*j+ε*j by ring]
      simp only [Real.exp_add]
      ring
    _ ≤ _ := by
      rw [add_mul]
      have hp := mul_le_mul_of_nonneg_right hc hj
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [hp,mul_nonneg hε hj])) hF) (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hp])) (mul_nonneg hC (mul_nonneg hA hL)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
