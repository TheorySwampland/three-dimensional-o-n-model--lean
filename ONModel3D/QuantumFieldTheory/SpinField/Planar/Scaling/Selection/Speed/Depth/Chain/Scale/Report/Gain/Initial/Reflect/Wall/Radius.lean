module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Iterate
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stopping the magnetic iteration at the last complete ratio inside a given wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory Stress.Fixed
open Selection.Network.Eliminate.Wall (Test)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {r t B : ℕ} {b C D : ℝ}

theorem stop (hB : 1 < B) (hb : 0 ≤ b) (hr : 0 < r) (ht : r ≤ t) :
    ∃ n : ℕ, B^n*r ≤ t ∧
      ((B:ℝ)^(-b))^n ≤ (B:ℝ)^b * ((r:ℝ)/t)^b ∧
      (n:ℝ) ≤ Real.log ((t:ℝ)/r) / Real.log B := by
  let n := Nat.log B (t/r)
  have hB' : (1:ℝ) < B := by exact_mod_cast hB
  have hB₀ : (0:ℝ) < B := zero_lt_one.trans hB'
  have ht₀ := hr.trans_le ht
  have h₁ : B^n*r ≤ t := (Nat.le_div_iff_mul_le hr).mp
    (Nat.pow_log_le_self _ (Nat.div_pos ht hr).ne')
  have h₂ : t < B^(n+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self hB _)
  refine ⟨n,h₁,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hB₀.le,mul_comm (-b),Real.rpow_natCast_mul hB₀.le,
      Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),
      ← Real.mul_rpow hB₀.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hb
    rw [inv_le_iff_one_le_mul₀' (by positivity),← mul_assoc,← mul_div_assoc,
      le_div_iff₀ (by positivity),one_mul,← pow_succ]
    exact_mod_cast h₂.le
  · rw [le_div_iff₀ (Real.log_pos hB'),← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₁

/-- Decomposition before resampling the strict interior of the outer wall. -/
def Split (ν : ProbabilityMeasure Ω) (r t : ℕ) (C D : ℝ) : Prop :=
  ∀ X : Test r, (∀ σ, 0 ≤ X.val σ) → ∃ Y : Test t,
    prediction Y.val t ≤ D * prediction X.val r ∧
    ∀ σ, |X.val σ - Y.val σ| ≤ C * ∫ τ, X.val τ ∂ν.toMeasure

theorem Split.mono {C' D' : ℝ} (h : Split ν r t C D) (hc : C ≤ C') (hd : D ≤ D') :
    Split ν r t C' D' := by
  intro X hX
  obtain ⟨Y,hy,h₁⟩ := h X hX
  exact ⟨Y,hy.trans (mul_le_mul_of_nonneg_right hd (prediction_nonneg _ _)),
    fun σ => (h₁ σ).trans (mul_le_mul_of_nonneg_right hc (integral_nonneg hX))⟩

theorem split {K : ℝ} (hB : 1 < B) (hb : 1 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h₁ : (2*C+1)*C/Real.log B ≤ K) (h₂ : D*(B:ℝ)^b ≤ K) (hr : 0 < r) (ht : r ≤ t)
    (h : ∀ i, r ≤ i → B*i ≤ t → ∃ E, Transfer ν i (B*i) ((B:ℝ)^(-b)) C C E)
    (hc : ∀ i, r ≤ i → i ≤ t → ∀ X : Test i, prediction X.val t ≤ D*prediction X.val i) :
    Split ν r t (K*Real.log ((t:ℝ)/r)) (K*((r:ℝ)/t)^b) := by
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B from hB)
  have hρ : (B:ℝ)^(-b) ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB']) (neg_le_neg hb)).trans ?_
    rw [Real.rpow_neg_one,← one_div]
    exact one_div_le_one_div_of_le two_pos hB'
  have hB₀ : 0 < B := Nat.zero_lt_of_lt hB
  obtain ⟨n,hn,hpow,hlog⟩ := stop hB (zero_le_one.trans hb) hr ht
  obtain ⟨P,hP⟩ := iterate hB₀ (Real.rpow_nonneg (Nat.cast_nonneg B) _) hρ hC n hr
    (fun i hi hi' => h i hi (hi'.trans hn))
  intro X hX
  refine ⟨enlarge hn (P X), ?_, fun σ => ?_⟩
  · refine (hc _ (Nat.le_mul_of_pos_left _ (pow_pos hB₀ n)) hn (P X)).trans
      ((mul_le_mul_of_nonneg_left (hP.step X) hD).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (prediction_nonneg _ _)
    refine (mul_le_mul_of_nonneg_left hpow hD).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  · refine (hP.positive X hX σ).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hX))
    have ht' : 0 ≤ Real.log ((t:ℝ)/r) := Real.log_nonneg
      ((one_le_div (by positivity)).mpr (by exact_mod_cast ht))
    exact (mul_le_mul_of_nonneg_right hlog (show 0 ≤ (2*C+1)*C by positivity)).trans
      ((show Real.log ((t:ℝ)/r)/Real.log B * ((2*C+1)*C) =
        (2*C+1)*C/Real.log B * Real.log ((t:ℝ)/r) by ring).trans_le
        (mul_le_mul_of_nonneg_right h₁ ht'))

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
