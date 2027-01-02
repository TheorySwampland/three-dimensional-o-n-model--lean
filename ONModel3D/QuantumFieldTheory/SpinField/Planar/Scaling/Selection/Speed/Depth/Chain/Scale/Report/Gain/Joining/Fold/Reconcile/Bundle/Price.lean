module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose the exterior precision after the maximal template length. Independent observations then preserve the fixed decay rate when restoring the test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle

open Filter Real TreeJet
open Exchange.Cost (Rate)

variable {k P : ℕ} {H C A : ℝ}

theorem exp_product {a b c d : ℝ} {n : ℕ} (h : a + d + n*c ≤ b) (j : ℕ) :
    exp (a*j) * exp (-b*j) * exp (c*j)^n ≤ exp (-d*j) := by
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]

/-- The precision for a terminal measurement can be set independently of any movement comparison. -/
theorem terminal_price (P : ℕ) (hH : 0 ≤ H) (hA : P*H+C+2 ≤ A) :
    ∀ᶠ j : ℕ in atTop, ∀ n ≤ P, ∀ σ δ : ℝ, σ ≤ 1 → δ ≤ 1 →
      exp (σ*j) * (((1+δ) * (n * exp (-A*j)) + 2*exp (-A*j))*exp (H*j)^n +
        exp (-A*j)*n*exp (H*j)^n) ≤ exp (-C*j) := by
  filter_upwards [Adjust.save (show C < C+1 by linarith) (3*P+2)] with j hj n hn σ δ hσ hδ
  have hn' : (n:ℝ) ≤ P := Nat.cast_le.mpr hn
  have h₁ : (1+δ)*n+2+n ≤ 3*(P:ℝ)+2 := by
    linarith only [hn',mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n)]
  have h₂ : σ + (C+1) + n*H ≤ A := by
    linarith only [mul_le_mul_of_nonneg_right hn' hH,hA,hσ]
  refine le_trans ?_ hj
  rw [show exp (σ*j) * (((1+δ) * (n * exp (-A*j)) + 2*exp (-A*j))*exp (H*j)^n +
      exp (-A*j)*n*exp (H*j)^n) =
      ((1+δ)*n+2+n) * (exp (σ*j) * exp (-A*j) * exp (H*j)^n) by ring]
  exact mul_le_mul h₁ (exp_product h₂ j) (by positivity) (by positivity)

private theorem projected (p : Rate k) (hl : 8*((P:ℝ)+6)*p.low ≤ p.decay)
    (j n : ℕ) (hn : n ≤ P) :
    exp (p.low*j) * p.E j * (p.B j)^(n+5) ≤ exp (-(3*p.decay/4)*j) := by
  unfold Rate.E Rate.B
  apply exp_product
  rw [Nat.cast_add,Nat.cast_ofNat]
  have h₀ := p.low_pos
  have h₁ : 3*p.high ≤ p.low := by linarith only [p.high_le,p.positive]
  have h₂ : (n:ℝ)*p.low ≤ P*p.low := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) h₀.le
  linarith only [hl,h₀,h₁,h₂,p.decay_pos,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)]

set_option maxHeartbeats 1400000 in
theorem trial_price (p : Rate k) (hl : 8*((P:ℝ)+6)*p.low ≤ p.decay)
    (hm : 2*(P*p.cap+2) ≤ p.power) :
    ∀ᶠ j : ℕ in atTop, ∀ n ≤ P,
      exp (p.low*j) * (p.η j*n*p.M j^n +
        (((1+Wedge.tolerance k)*(n*(506*p.B j^5*p.E j)) + 2*p.τ j)*p.B j^n +
          p.η j*n*p.M j^n)) ≤ exp (-(p.decay/2)*j) := by
  let K := (P:ℝ)+((1+Wedge.tolerance k)*(P*506)+2+P)
  have hd : p.decay/2 < 3*p.decay/4 := by linarith only [p.decay_pos]
  filter_upwards [p.late,Adjust.save hd K] with j hj hs n hn
  have h₀ : (n:ℝ) ≤ P := Nat.cast_le.mpr hn
  have hm' : exp (p.low*j) * p.η j * (p.M j)^n ≤ exp (-(3*p.decay/4)*j) := by
    unfold Rate.η Rate.M
    apply exp_product
    linarith only [hm,p.margin,p.small,mul_le_mul_of_nonneg_right h₀ p.cap_pos.le]
  have hb := projected p hl j n hn
  have he : exp (p.low*j) * p.τ j * (p.B j)^n ≤ exp (-(3*p.decay/4)*j) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hj.bounds.high (exp_pos _).le)
      (pow_le_pow_right₀ hj.bounds.size (Nat.le_add_right n 5))
      (pow_nonneg hj.bounds.height n) (mul_nonneg (exp_pos _).le hj.bounds.price)).trans hb
  have ht := (Wedge.tolerance_pos k).le
  refine le_trans ?_ hs
  unfold K
  conv_rhs => rw [add_mul,add_mul _ (P:ℝ),add_mul _ (2:ℝ)]
  have h₁ := mul_le_mul h₀ hm' (by unfold Rate.η Rate.M; positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℝ) ≤ 506))
    (add_nonneg zero_le_one ht)) hb (by unfold Rate.E Rate.B; positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  refine (le_of_eq ?_).trans (add_le_add h₁ (add_le_add (add_le_add h₂ h₃) h₁))
  rw [pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle
end
