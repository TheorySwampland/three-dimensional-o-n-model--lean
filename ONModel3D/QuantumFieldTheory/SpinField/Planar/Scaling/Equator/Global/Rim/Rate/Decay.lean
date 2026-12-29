module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Decay.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reuse the height at successive doublings of the window. Inserting
the quarter power bound at the tip gives a square root. The second
pass preserves the logarithmic loss and is uniform over the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Filter Real
open scoped Topology

variable {f : ℝ → ℝ} {q₀ a b d : ℝ}

/-- Subtract a multiple of the cost to make the iteration monotone.
Only the original bound is needed to remove the last term. -/
private theorem halve (hf : ∀ q, 0 < q → q ≤ q₀ → f q ≤ d*q^(1/4:ℝ))
    (P : ℝ → ℝ) {D ρ : ℝ} (hD : 0 ≤ D) (hρ : ρ < 1)
    (hp : ∀ q, 0 < q → q ≤ q₀ → 0 ≤ P q)
    (hr : ∀ q, 0 < q → q ≤ q₀ → P (q/2) ≤ ρ * P q)
    (hs : ∀ q, 0 < q → q ≤ q₀ → f q ≤ f (q/2) + D * P q) :
    ∀ q, 0 < q → q ≤ q₀ → f q ≤ D / (1-ρ) * P q := by
  let C := D / (1-ρ)
  have hC : 0 ≤ C := div_nonneg hD (sub_pos.mpr hρ).le
  have he : C * (1-ρ) = D := div_mul_cancel₀ D (sub_pos.mpr hρ).ne'
  intro q hq hq'
  apply sub_nonpos.mp
  let u (n : ℕ) := q * (1/2:ℝ)^n
  have hu (n) : 0 < u n ∧ u n ≤ q₀ :=
    ⟨by unfold u; positivity,
      (mul_le_of_le_one_right hq.le (pow_le_one₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1))).trans hq'⟩
  have hi (n) : f q - C * P q ≤ f (u n) - C * P (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show u (n+1) = u n / 2 by unfold u; rw [pow_succ]; ring]
      have hz := hs _ (hu n).1 (hu n).2
      rw [← he] at hz
      linarith only [ih,hz,mul_le_mul_of_nonneg_left (hr _ (hu n).1 (hu n).2) hC]
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa only [u,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul q
  have ht' := (ht.rpow_const_nhds_zero (by norm_num : 0 < (1/4:ℝ))).const_mul d
  rw [mul_zero] at ht'
  refine ge_of_tendsto ht' (Eventually.of_forall fun n => ?_)
  exact (hi n).trans ((sub_le_self _ (mul_nonneg hC (hp _ (hu n).1 (hu n).2))).trans
    (hf _ (hu n).1 (hu n).2))

private theorem tip {q α : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (a*q^2)^α = a^α * q^(2*α) := by
  rw [mul_rpow ha.le (sq_nonneg q),← rpow_natCast_mul hq.le,Nat.cast_ofNat]

private theorem log_half (q : ℝ) (hq : 0 < q) :
    (q/2) * (2 + |log (q/2)|) ≤ 3/4 * (q * (2 + |log q|)) := by
  have hh := abs_sub (log q) (log 2)
  rw [abs_of_pos (log_pos (by norm_num : (1:ℝ) < 2))] at hh
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [log_div hq.ne' (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hh hq.le,
    mul_le_mul_of_nonneg_left he hq.le,mul_nonneg hq.le (abs_nonneg (log q))]

theorem improve (h₀ : 0 < q₀) (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ∃ q₁ C : ℝ, 0 < q₁ ∧ 0 ≤ C ∧ ∀ f : ℝ → ℝ,
      (∀ q, 0 < q → q ≤ q₀ → f q ≤ d*q^(1/4:ℝ)) →
      (∀ q, 0 < q → q ≤ q₀ → f q ≤ f (q/2) + 4*f (a*q^2) + b*q*(1+|log q|)) →
      ∀ q, 0 < q → q ≤ q₁ → f q ≤ C*q*(1+|log q|) := by
  let Q := min q₀ (min 1 (1/a))
  have hQ : 0 < Q := by unfold Q; positivity
  have small {q} (hq : q ≤ Q) : q ≤ 1 := (le_min_iff.mp (le_min_iff.mp hq).2).1
  have close {q} (hq : 0 < q) (hq' : q ≤ Q) : a*q^2 ≤ Q := by
    have he := (le_div_iff₀' ha).mp (le_min_iff.mp (le_min_iff.mp hq').2).2
    rw [sq,← mul_assoc]
    exact (mul_le_of_le_one_left hq.le he).trans hq'
  have sub {q} (hq : q ≤ Q) : q ≤ q₀ := (le_min_iff.mp hq).1
  obtain ⟨L,hL,hl⟩ := log_power (by norm_num : (1/2:ℝ) < 1)
  let ρ := (1/2:ℝ)^(1/2:ℝ)
  have hρ : ρ < 1 := rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let D := 4*d*a^(1/4:ℝ) + b*L
  let B := D / (1-ρ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := div_nonneg hD (sub_pos.mpr hρ).le
  let E := 4*B*a^(1/2:ℝ) + b
  have hE : 0 ≤ E := by unfold E; positivity
  let C := E / (1-3/4)
  have hC : 0 ≤ C := div_nonneg hE (by norm_num)
  refine ⟨Q,2*C,hQ,by positivity,fun f hf hs => ?_⟩
  have hf' := fun q hq hq' => hf q hq (sub hq')
  have root : ∀ q, 0 < q → q ≤ Q → f q ≤ B * q^(1/2:ℝ) := by
    refine halve hf' (fun q => q^(1/2:ℝ)) hD hρ (fun q hq _ => by positivity)
      (fun q hq _ => ?_) (fun q hq hq' => ?_)
    · unfold ρ
      rw [show q/2 = (1/2)*q by ring,mul_rpow (by norm_num) hq.le]
    have hu := hf' (a*q^2) (by positivity) (close hq hq')
    rw [tip ha hq,show (2:ℝ)*(1/4) = 1/2 by norm_num] at hu
    unfold D
    linarith only [hs q hq (sub hq'),hu,mul_le_mul_of_nonneg_left (hl q hq (small hq')) hb]
  let P (q : ℝ) := q * (2 + |log q|)
  have hp (q) (hq : 0 < q) (_ : q ≤ Q) : 0 ≤ P q := by unfold P; positivity
  have step (q) (hq : 0 < q) (hq' : q ≤ Q) : f q ≤ f (q/2) + E * P q := by
    have hu := root (a*q^2) (by positivity) (close hq hq')
    rw [tip ha hq,show (2:ℝ)*(1/2) = 1 by norm_num,rpow_one] at hu
    have h₁ : q ≤ P q := le_mul_of_one_le_right hq.le (by linarith only [abs_nonneg (log q)])
    have h₂ : q * (1+|log q|) ≤ P q :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    unfold E
    linarith only [hs q hq (sub hq'),hu,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*B*a^(1/2:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h₂ hb]
  intro q hq hq'
  have h := halve hf' P hE (by norm_num : (3/4:ℝ) < 1) hp (fun t ht _ => log_half t ht)
    step q hq hq'
  change f q ≤ C * (q * (2+|log q|)) at h
  linarith only [h,mul_nonneg (mul_nonneg hC hq.le) (abs_nonneg (log q))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
