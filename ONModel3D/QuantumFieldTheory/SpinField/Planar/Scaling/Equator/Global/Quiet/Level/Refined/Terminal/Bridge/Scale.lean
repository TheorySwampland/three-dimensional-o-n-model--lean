module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pick a full interval of initial factors yielding a clipping radius between eighteen and nineteen grid steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

theorem initial (hs : 0 < s) (hu : s ≤ 1) :
    ∃ n : ℕ, ∃ u : ℝ, 1 ≤ u ∧ u + 1/100 ≤ 2 ∧ (1/4:ℝ)^n ≤ s^2 ∧
      ∀ t ∈ Ioo u (u+1/100), 18 * step t n ≤ s ∧ s ≤ 19 * step t n := by
  have he : ∃ n : ℕ, (37:ℝ)/2 < s*2^n := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop
      (37/2/s)).exists
    exact ⟨n,(div_lt_iff₀' hs).mp hn⟩
  let n := Nat.find he
  have hn : 37/2 < s*2^n := Nat.find_spec he
  have hn' : s*2^n ≤ 37 := by
    have h₀ : n ≠ 0 := by
      intro h
      rw [h,pow_zero,mul_one] at hn
      linarith only [hu,hn]
    have hm := le_of_not_gt (Nat.find_min he (show n-1 < n by omega))
    calc
      _ = (s*2^(n-1))*2 := by rw [mul_assoc,← pow_succ,show n-1+1=n by omega]
      _ ≤ 37 := by linarith only [hm]
  refine ⟨n,max 1 (s*2^n/19),le_max_left ..,?_,?_,?_⟩
  · rcases max_choice (1:ℝ) (s*2^n/19) with h|h <;> rw [h] <;> linarith only [hn']
  · rw [show (1:ℝ)/4=(1/2)^2 by norm_num,← pow_mul,mul_comm (2:ℕ),pow_mul,div_pow,one_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
      (by linarith only [hn])) 2
  intro t ht
  obtain ⟨h₁,h₂⟩ := ht
  rw [step,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  rcases max_choice (1:ℝ) (s*2^n/19) with h|h <;> rw [h] at h₁ h₂ <;>
    constructor <;> linarith only [h₁,h₂,hn,hn',h,le_max_right (1:ℝ) (s*2^n/19)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
