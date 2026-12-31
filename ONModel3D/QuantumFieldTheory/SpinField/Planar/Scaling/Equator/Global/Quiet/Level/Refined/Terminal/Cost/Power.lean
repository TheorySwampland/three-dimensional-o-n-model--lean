module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Size
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose an arbitrarily small loss on the shoulder length while retaining a strict gain on every cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Real Set Filter
open scoped Topology

variable {C h B γ D K R A a b α σ μ ν : ℝ}

theorem power_zero (ha : 0 < a) :
    Tendsto (fun h : ℝ => h^a) (𝓝[>] 0) (𝓝 0) :=
  (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).rpow_const_nhds_zero ha

theorem power_tendsto (ha : 0 < a) :
    Tendsto (fun h : ℝ => h^a) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨power_zero ha,
    eventually_mem_nhdsWithin.mono fun _ hh => Real.rpow_pos_of_pos hh a⟩

theorem power_gain (hab : b < a) (hD : 0 < D) (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^a ≤ D*h^b := by
  have ht := (power_zero (sub_pos.mpr hab)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hD,self_mem_nhdsWithin] with h he hh
  have h₀ : 0 < h := hh
  rw [rpow_sub h₀,← mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos h₀ _)] at he
  exact he

structure Gain (γ μ : ℝ) : Prop where
  pos : 0 < μ
  small : μ < 1/8
  saving : 1 + μ/2 < (1-μ)*(γ+1)

theorem gains (hg : 0 < γ) (hn : 0 < ν) :
    ∃ μ : ℝ, 2*μ ∈ Ioo 0 ν ∧ Gain γ μ := by
  obtain ⟨μ,hμ,h⟩ := exists_between (lt_min (show (0:ℝ) < 1/8 by norm_num)
    (lt_min (show 0 < ν/2 by positivity) (show 0 < γ/(γ+2) by positivity)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  rw [lt_div_iff₀ (by positivity)] at h₄
  exact ⟨μ,⟨by positivity,by linarith only [h₃]⟩,hμ,h₁,by linarith only [h₄,hμ]⟩

theorem Gain.exponent (g : Gain γ μ) : 0 < 1-μ := by linarith only [g.small]

theorem Gain.shoulder (g : Gain γ μ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2*h^(1-μ) ≤ h^(1-2*μ) := by
  simpa only [one_mul] using power_gain (show 1-2*μ < 1-μ by linarith only [g.pos])
    zero_lt_one 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
