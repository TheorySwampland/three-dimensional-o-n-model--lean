module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Fund
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the clipping exponent after the terminal estimate.
This leaves a strictly positive gain for all three contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Filter Set Real
open Bow.Fan (width)
open scoped Topology

variable {β a b σ ε : ℝ} {m : ℕ}

theorem width_small (hm : 1/(m:ℝ) ≤ 1/2) (hβ : β ∈ Ioc 0 1) (he : 0 < ε)
    (hh : β ≤ ε^2) : Fan.width m β ∈ Ioc 0 ε := by
  refine ⟨rpow_pos_of_pos hβ.1 _,?_⟩
  apply le_trans (rpow_le_rpow_of_exponent_ge hβ.1 hβ.2
    (show (1:ℝ)/2 ≤ 1-1/(m:ℝ) by linarith only [hm]))
  rw [← sqrt_eq_rpow]
  exact (sqrt_le_iff).mpr ⟨he.le,hh⟩

theorem width_le (hβ : β ∈ Ioc 0 1) (m : ℕ) : β ≤ Fan.width m β := by
  calc
    β = β ^ (1:ℝ) := (rpow_one _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_ge hβ.1 hβ.2 (sub_le_self _ (by positivity))

theorem width_bound (hβ : β ∈ Ioc 0 1) (ha : 0 < a)
    (hm : 1/(m:ℝ) < a/(2*(1+a))) (hs : σ ≤ a/2) :
    Fan.width m β ^ (1+a) ≤ β^(1+σ) := by
  rw [Fan.width,← rpow_mul hβ.1.le]
  exact rpow_le_rpow_of_exponent_ge hβ.1 hβ.2
    (by linarith only [(lt_div_iff₀ (by positivity : 0 < 2*(1+a))).mp hm,hs])

theorem combine {D E : ℝ} (hβ : β ∈ Ioc 0 1) (hd : 0 < D) (he : 0 < E)
    (ha : 0 < a) (hm : 1/(m:ℝ) < a/(2*(1+a))) (hn : 1/(m:ℝ) < 1/10)
    (hs : σ ≤ min (1/8) (min (a/2) b)) :
    Fan.width m β ^ ((5:ℝ)/4) + E*β^(1+b) + 16*(D*Fan.width m β^(1+a)) ≤
      (1+E+16*D)*β^(1+σ) := by
  obtain ⟨hs₁,hs'⟩ := le_min_iff.mp hs
  obtain ⟨hs₂,hs₃⟩ := le_min_iff.mp hs'
  have h₁ := width_bound hβ (by norm_num : (0:ℝ) < 1/4)
    (by linarith only [hn] : 1/(m:ℝ) < (1/4)/(2*(1+1/4))) (by linarith only [hs₁] : σ ≤ 1/4/2)
  rw [show (1:ℝ)+1/4 = 5/4 by norm_num] at h₁
  have h₂ := rpow_le_rpow_of_exponent_ge hβ.1 hβ.2 (show 1+σ ≤ 1+b by linarith only [hs₃])
  have h₃ := width_bound hβ ha hm hs₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ he.le,mul_le_mul_of_nonneg_left h₃ hd.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
