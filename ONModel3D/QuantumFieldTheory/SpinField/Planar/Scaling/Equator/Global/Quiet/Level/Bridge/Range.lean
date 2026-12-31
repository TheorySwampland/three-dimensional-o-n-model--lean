module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Shallow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a radius range before the source strength. The change of
background uses the eleven-tenths power of the radius. Below
the strong-field threshold this length is already small enough. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Filter Biarc Wing
open scoped Topology

def short (R : ℝ) := R^(11/10:ℝ)

structure Range (w L η R : ℝ) : Prop where
  small : R ∈ Ioc (0:ℝ) (1/10^81)
  room : R ≤ w
  boost : 10*R ≤ L
  cutoff : short R ∈ Ioc (0:ℝ) (R/1000)
  narrow : 10^15*R^2 ≤ short R
  height : 10^20*R^2 ≤ η*short R
  price : R^5 ≤ short R^4

variable {w L η R : ℝ}

theorem choose_range (hw : 0 < w) (hL : 0 < L) (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∀ R ∈ Ioc 0 u, Range w L η R := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/10))
  have h₂ := hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 9/10))
  rw [zero_rpow (by norm_num : (1/10:ℝ) ≠ 0)] at h₁
  rw [zero_rpow (by norm_num : (9/10:ℝ) ≠ 0)] at h₂
  obtain ⟨u,hp,hu,hs,hb,hc,hn,hh⟩ := (show ∀ᶠ u : ℝ in 𝓝[>] 0,
      0 < u ∧ u ≤ w ∧ u ≤ 1/10^81 ∧ u ≤ L/10 ∧ u^(1/10:ℝ) ≤ 1/1000 ∧
      u^(9/10:ℝ) ≤ 1/10^15 ∧ u^(9/10:ℝ) ≤ η/10^20 from by
    filter_upwards [self_mem_nhdsWithin,hz.eventually_le_const hw,
      hz.eventually_le_const (by norm_num : (0:ℝ) < 1/10^81),
      hz.eventually_le_const (show 0 < L/10 by positivity),
      h₁.eventually_le_const (by norm_num : (0:ℝ) < 1/1000),
      h₂.eventually_le_const (by norm_num : (0:ℝ) < 1/10^15),
      h₂.eventually_le_const (show 0 < η/10^20 by positivity)]
      with u h h₁' h₂' h₃ h₄ h₅ h₆ using ⟨h,h₁',h₂',h₃,h₄,h₅,h₆⟩).exists
  refine ⟨u,hp,fun R hr => ?_⟩
  have ha := hr.1
  have h₃ := rpow_le_rpow ha.le hr.2 (by norm_num : (0:ℝ) ≤ 1/10)
  have h₄ := rpow_le_rpow ha.le hr.2 (by norm_num : (0:ℝ) ≤ 9/10)
  have he : R^2 = R^(9/10:ℝ)*short R := by
    rw [short,← rpow_add ha,show (9/10:ℝ)+11/10 = (2:ℕ) by norm_num,rpow_natCast]
  have ht : 0 < short R := rpow_pos_of_pos ha _
  refine ⟨⟨ha,hr.2.trans hs⟩,hr.2.trans hu,by linarith only [hr.2,hb],⟨ht,?_⟩,?_,?_,?_⟩
  · rw [short,show (11/10:ℝ) = 1/10+1 by norm_num,rpow_add_one ha.ne']
    linarith only [mul_le_mul_of_nonneg_right (h₃.trans hc) ha.le]
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right (h₄.trans hn) ht.le]
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right (h₄.trans hh) ht.le]
  rw [short,← rpow_mul_natCast ha.le,← rpow_natCast R 5]
  exact rpow_le_rpow_of_exponent_ge ha (by linarith only [hs,hr.2]) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
