module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Section

/-! Choose the argument of the recursion and normalize by its squared size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (action prismMap uniform rate side prismGain torusGain)
open Large.Plane (localRatio familyRatio)
open Large.Charge (pairFamily)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

open Moderate.Closure (exists_scale eventually_small log_familyRatio_le bulk_le_of_section free_of_step)
variable {t w C : ℝ} {l M : ℕ}

theorem normal {x y : ℝ} (hC : 0 < C) (ht : 0 < t) (hw : t^width ≤ scale l t)
    (hx : 20*p*4^l * (t^2 / 2 * x) ≤ (1 + 16*slack) * ((scale l t)^2 / 2 * y) + C*t^power) :
    x ≤ gain * y + (2*p*C/5) * t^(power-2*width) := by
  have hp := zero_lt_one.trans p_gt
  have hw₀ := scale_pos l ht
  have hd : (scale l t)^2 = 4^l * (2*p*t)^2 := by
    rw [scale,mul_pow,← pow_mul,mul_comm l,pow_mul]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*p / (5*(scale l t)^2))
  have hl : 2*p / (5*(scale l t)^2) * (20*p*4^l * (t^2 / 2 * x)) = x := by
    rw [hd]; field_simp; ring
  have hr : 2*p / (5*(scale l t)^2) * ((1 + 16*slack) * ((scale l t)^2 / 2 * y)) = gain * y := by
    rw [gain]; field_simp
  rw [hl,mul_add,hr] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  rw [Real.rpow_sub ht,mul_comm (2:ℝ) width,Real.rpow_mul ht.le,Real.rpow_two]
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  calc
    _ = 2*p*C/5 * t^power / (scale l t)^2 := by ring
    _ ≤ _ := by gcongr

theorem choose : ∃ t₀ > (0:ℝ), ∀ t : ℝ, 0 < t → t < t₀ →
    ∃ l, t^width ≤ scale l t ∧ scale l t ≤ 2*t^width ∧ scale l t ≤ 1 := by
  have hp := zero_lt_one.trans p_gt
  obtain ⟨T,hT,ha⟩ := eventually_small width_pos (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨U,hU,hb⟩ := eventually_small (sub_pos.mpr width_lt) (by positivity : 0 < 1/(2*p))
  refine ⟨min T U,lt_min hT hU,fun t ht h => ?_⟩
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp h
  have h₁ := ha t ht ht₁
  have h₂ := hb t ht ht₂
  have h₃ : 2*p*t ≤ t^width := by
    rw [Real.rpow_sub ht,Real.rpow_one,div_le_div_iff₀ (by positivity) (by positivity)] at h₂
    simpa only [mul_comm t,one_mul] using h₂
  obtain ⟨l,hl,hu⟩ := exists_scale (by positivity) h₃
  exact ⟨l,hl,hu,hu.trans (by linarith)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure
end
