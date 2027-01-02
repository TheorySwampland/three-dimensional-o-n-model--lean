module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Late
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reserve one error exponent for the comparison and an arbitrarily
larger one for the change of representation. The latter can vary
without increasing the exponential price of the raw tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Filter Finset Real PowerSeries WordJet TreeJet
open Exchange.Cost (Rate)
open scoped Classical Topology

variable {k j : ℕ} {p : Rate k} {D C ε χ : ℝ}

def factor (k : ℕ) := 2*((k:ℝ)+1)*((k:ℝ)+15)

theorem early (p : Rate k) (j : ℕ) : p.τ j*p.M j ≤ p.η j := by
  rw [Rate.τ,Rate.M,Rate.η,← exp_add,exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [p.price,p.large]) (Nat.cast_nonneg _)

theorem fixed_price (h : p.Late j) : loss h.bounds ≤ factor k * p.η j := by
  have hh := early p j
  have he := (mul_le_mul_of_nonneg_left (p.base j) (show 0 ≤ p.τ j from (exp_pos _).le)).trans hh
  rw [loss,factor,mul_assoc (2*((k:ℝ)+1)) _ (p.η j)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change ((k:ℝ)+1)*p.η j + p.τ j*p.B j + p.τ j*p.M j + p.τ j*(4*(3*p.M j)) ≤ _
  linarith only [hh,he]

structure Budget (p : Rate k) (j : ℕ) (C D ε χ : ℝ) : Prop where
  late : p.Late j
  fit : C ≤ 6*p.B j
  variation : Arm.test ε k j ≤ exp (-p.low*j)*p.s j
  small : exp (-p.low*j)*(6*p.B j) ≤ χ
  removed : 10*loss late.bounds ≤ p.E j
  direct : p.τ j*p.M j ≤ exp (-(D+p.low)*j)
  retained : 4*loss late.bounds ≤ exp (-(D+p.low)*j)
  price : exp (p.low*j)*(6*p.M j) ≤ exp ((p.cap+2)*j)

set_option maxHeartbeats 1200000 in
theorem budget (p : Rate k) (C : ℝ) (hχ : 0 < χ)
    (hp : 2*(D+2) ≤ p.power) (hl : p.low ≤ ε/(2*((k:ℝ)+1))) :
    ∀ᶠ j : ℕ in atTop, Budget p j C D ε χ := by
  have hh : D + p.low < p.power/2 := by linarith only [hp,p.margin,p.small]
  have hs : p.decay < p.power/2 := by linarith only [p.price,p.large,p.small]
  have he : 0 < p.low - 3*p.high := by linarith only [p.high_le,p.positive]
  have h₀ : 0 < 2 - p.low := by linarith only [p.margin,p.small]
  filter_upwards [p.late,Leaf.absorb (mul_pos (by norm_num : (0:ℝ) < 3) p.positive) C,
    Leaf.absorb he (6/χ),Adjust.save hs (10*factor k),Adjust.save hh (4*factor k),
    Leaf.absorb h₀ 6] with j ht hc he' h₁ h₂ h₃
  have hb : 0 < p.B j := exp_pos _
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  change C ≤ p.B j at hc
  refine ⟨ht,hc.trans (by linarith only [hb]),?_,?_,?_,?_,?_,?_⟩
  · rw [Rate.s,Arm.test,Arm.test,← exp_add,exp_le_exp,← add_mul]
    have hu := (le_div_iff₀ (by positivity : (0:ℝ) < 2*((k:ℝ)+1))).mp hl
    refine mul_le_mul_of_nonneg_right ?_ hj
    have hh₁ : 2*p.low ≤ ε/((k:ℝ)+1) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hu])
    have hh₂ : p.low/((k:ℝ)+1) ≤ p.low :=
      div_le_self p.low_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith only [hh₁,hh₂]
  · have hb' := (div_le_iff₀ hχ).mp he'
    rw [Rate.B,mul_left_comm,← exp_add,
      show -p.low*j+3*p.high*j = -((p.low-3*p.high)*j) by ring,exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm χ]
    exact hb'
  · refine (mul_le_mul_of_nonneg_left (fixed_price ht) (by norm_num : (0:ℝ) ≤ 10)).trans ?_
    rw [← mul_assoc]
    exact h₁
  · exact (early p j).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hh.le) hj))
  · refine (mul_le_mul_of_nonneg_left (fixed_price ht) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc]
    exact h₂
  rw [Rate.M,mul_left_comm,← exp_add]
  exact (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
