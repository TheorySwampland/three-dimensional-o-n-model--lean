module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Magnetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the fixed exponential budgets from the accuracy requested by the consumer. Polynomial and constant losses are absorbed at a strict margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Expense (Price exponent)
open scoped Topology

variable {ν : State} {m j c P : ℕ} {a b ε ρ τ M H Z R G : ℝ}

theorem absorb_power (ha : a < b) (K : ℝ) (P : ℕ) :
    ∀ᶠ j : ℕ in atTop, K * (j:ℝ)^P * exp (a*j) ≤ exp (b*j) := by
  filter_upwards [Expense.polynomial (sub_pos.mpr ha) K P] with j hj
  exact (mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq
    (by rw [← exp_add,sub_mul,sub_add_cancel])

theorem absorb (ha : a < b) (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, K * exp (a*j) ≤ exp (b*j) := by
  simpa only [pow_zero,mul_one] using absorb_power ha K 0

theorem geometric (hj : 1 ≤ j) (m : ℕ) :
    ((width m * width m^j:ℕ):ℝ) ≤ exp (2*width m*j) := by
  have h₁ : (width m:ℝ) ≤ exp ((width m:ℝ)*j) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ (width m:ℝ)) (Nat.one_le_cast.mpr hj)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have h₂ : (width m:ℝ)^j ≤ exp ((width m:ℝ)*j) := by
    rw [mul_comm,exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  rw [Nat.cast_mul,Nat.cast_pow,two_mul,add_mul,exp_add]
  exact mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le

theorem gaussian (he : 0 ≤ ε) (hc : 1 ≤ c) (H : ℝ) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ ((width m * width m^j:ℕ):ℝ) →
      exp (-(((c*j:ℕ):ℝ)^2))*exp (H*j) ≤ exp (ε/4*j)*(h^3)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (H+6*width m)]
    with j hj hs h hh hu
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hh 3)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le
    (hu.trans (geometric hj m)) 3) (by positivity)).trans ?_
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_ofNat]
  have h₁ : (j:ℝ)^2 ≤ ((c*j:ℕ):ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hc)) _
  linarith only [h₁,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg j),
    mul_nonneg he (Nat.cast_nonneg (α := ℝ) j)]

structure Paid (w : Price ν m ρ) (c P j : ℕ) (M Z H R τ ε G : ℝ) : Prop where
  alone : exp (fee w M * ((c*j:ℕ):ℝ)) ≤ exp (G*j)
  together : 3*(exp (fee w M * ((c*j:ℕ):ℝ)) * exp (H*j)) ≤ exp (G*j)
  near : 3*(Z*exp (exponent w.C M 2 m * ((c*j:ℕ):ℝ))*(6*exp (τ*j))) ≤ exp (G*j)
  ordinary : 2*M*exp (3*ρ*((c*j:ℕ):ℝ)) ≤ exp (ε*j)
  polynomial : (3*Z*(2*M)*(w.C*(3*64))*6) * (j:ℝ)^(4*P) * exp (τ*j) ≤ exp (ε*j)
  distant : 3*(2*M*(w.C*1024))*(R*8^3+1) * exp ((3*ρ*c+ε/4)*j) ≤ exp (ε*j)
  residual : ∀ h : ℝ, 0 < h → h ≤ ((width m * width m^j:ℕ):ℝ) →
    exp (-(((c*j:ℕ):ℝ)^2))*exp (H*j) ≤ exp (ε/4*j)*(h^3)⁻¹

set_option maxHeartbeats 1400000 in
theorem payments (w : Price ν m ρ) (hc : 1 ≤ c) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (he : 0 < ε) (ht : 0 < τ) (ht' : τ ≤ ε/4) (hρ : 4*ρ*c ≤ ε/2)
    (P : ℕ) (Z R : ℝ) :
    ∃ G ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop, Paid w c P j M Z H R τ ε G := by
  let G := 1 + fee w M*c + H + τ
  have hn := (fee_positive w hM).le
  have h₁ : fee w M*c ≤ G := by unfold G; linarith only [ht,hH]
  have h₂ : fee w M*c + H < G := by unfold G; linarith only [ht]
  have h₃ : exponent w.C M 2 m*c + τ < G := by
    unfold G fee
    linarith only [hH,Nat.cast_nonneg (α := ℝ) c]
  have h₄ : 3*ρ*c < ε := by linarith only [he,hρ]
  have h₅ : 3*ρ*c+ε/4 < ε := by linarith only [he,hρ]
  have h₆ : τ < ε := by linarith only [he,ht']
  refine ⟨G,by
    unfold G
    linarith only [mul_nonneg hn (Nat.cast_nonneg (α := ℝ) c),hH,ht],?_⟩
  filter_upwards [absorb h₂ 3,absorb h₃ (3*Z*6),absorb h₄ (2*M),
    absorb_power h₆ (3*Z*(2*M)*(w.C*(3*64))*6) (4*P),
    absorb h₅ (3*(2*M*(w.C*1024))*(R*8^3+1)),gaussian he.le hc H m]
    with j hj hk hl hp hd hr
  refine ⟨?_,?_,?_,?_,hp,hd,hr⟩
  · rw [Nat.cast_mul,← mul_assoc,exp_le_exp]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  · rwa [Nat.cast_mul,← exp_add,← mul_assoc,← add_mul]
  · rw [Nat.cast_mul,← mul_assoc (exponent ..),mul_mul_mul_comm,
      ← exp_add,← add_mul,← mul_assoc,← mul_assoc]
    exact hk
  rwa [Nat.cast_mul,← mul_assoc (3*ρ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
