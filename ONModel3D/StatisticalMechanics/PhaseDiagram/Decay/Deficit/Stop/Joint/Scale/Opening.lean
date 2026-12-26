module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Polynomial

/-! The mark gain of the starting pair also pays for the scalar threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

open Filter
open Joint (radius pairRadius reserve thickness startGain)
open Joint.Control (shrink initialCost)
variable {κ b c : ℝ} {n H : ℕ}

theorem geometric (κ : ℝ) (n : ℕ) : (1/2:ℝ)^firstOrder κ n ≤ reserve κ 1 n := by
  have h₁ : (1/2:ℝ) ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  refine (pow_le_pow_left₀ (by norm_num) h₁ _).trans ?_
  rw [← Real.exp_natCast_mul,Joint.reserve,Joint.depth,Real.rpow_one]
  exact Real.exp_le_exp.mpr (by linarith [show (n:ℝ)^κ ≤ firstOrder κ n from Nat.le_ceil _])

theorem opening (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6) (hc : δ ≤ c) :
    ∀ᶠ n : ℕ in atTop, initialCost κ c n ≤ 10 * (n:ℝ)^(-index κ δ) := by
  have hi : -(1/2:ℝ)*c + κ/1000 < -index κ δ := by unfold index; linarith
  have ht := (Joint.reserve_small hκ one_pos (index κ δ)).const_mul ((4:ℝ)^(1/16:ℝ))
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,power_le (16*4^c) hi,
    ht.eventually_le_const zero_lt_one] with n hn h₁ h₂
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₃ : 4 * (thickness n ^ c / pairRadius κ n) * 4^c ≤ (n:ℝ)^(-index κ δ) := by
    refine le_trans (le_of_eq ?_) h₁
    rw [Joint.thickness,Joint.pairRadius,Joint.radius,← Real.rpow_mul hn'.le,
      Real.rpow_neg hn'.le (κ/1000),Real.rpow_add hn']
    field_simp
    norm_num
  have h₄ : (4:ℝ)^(1/16:ℝ) * reserve κ 1 n ≤ (n:ℝ)^(-index κ δ) := by
    rw [Real.rpow_neg hn'.le,← one_div,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) h₂
  rw [Joint.Control.initialCost,Joint.startGain]
  linarith only [h₃,h₄,Real.rpow_nonneg hn'.le (-index κ δ),
    mul_le_mul_of_nonneg_left (geometric κ n) (show 0 ≤ (4:ℝ)^(1/16:ℝ) by positivity)]

theorem cheap (hκ : 0 < κ) (A d D δ b : ℝ) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, Slice.Cheap (firstOrder κ n) A d D ((atScale κ b δ n H).x^2) := by
  filter_upwards [Slice.eventually_cheap hκ A d D ((H+1)*2)] with n hn
  have h : (atScale κ b δ n H).x^2 = (n:ℝ)^(-(((H+1)*2 : ℕ):ℝ)) := by
    simp only [atScale,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    congr 1
    push_cast
    ring
  rwa [h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
