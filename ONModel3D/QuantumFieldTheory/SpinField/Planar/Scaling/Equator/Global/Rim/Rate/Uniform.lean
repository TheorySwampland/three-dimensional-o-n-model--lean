module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Envelope
import Mathlib.Tactic.Ring

/-! Uniformity in the opening estimate. The cutoff is chosen before the
fixed-gap cost. The constants are then valid for all functions admitting
any finite initial bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real

variable {F : ℝ → ℝ → ℝ → ℝ} {κ c C D δ t K ν : ℝ}

/-- The opening and its final constant can be chosen independently of
the coefficient supplied by either initialization. -/
theorem uniform (hk : 1/8 ≤ κ) (hκ : κ < 1) (hc : 0 < c) (hu : c ≤ 1)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ δ ∧ 2*q₀ ≤ c ∧ ∀ D : ℝ, 0 ≤ D →
      ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ ∀ F : ℝ → ℝ → ℝ → ℝ, Ordered F →
        Expansion F κ c C D q₀ → Start F q₀ → Sharp F κ t K := by
  obtain ⟨L,hL,hlog⟩ := log_power (by norm_num : (1/4:ℝ) < 1)
  obtain ⟨q₀,hq,hl,hqc,ht⟩ := cutoff hc hδ C L
  refine ⟨q₀,hq,hl,hqc,fun D hD => ?_⟩
  obtain ⟨B,hB,hb⟩ := absorb hk hc hu hC hD hq hqc hL hlog ht
  obtain ⟨W,hW,hw⟩ := wide hk hκ hc hu hC hD hq hqc hB
  obtain ⟨t,K,ht,hK,hk'⟩ := sharpen hk hκ hc hu hC hD hq hqc hW
  exact ⟨t,K,ht,hK,fun F ho he hi =>
    hk' F ho he (hw F ho he (hb F ho he hi))⟩

/-- Turn the logarithmic bound into an estimate with an exponent
below one, using the actual height as the argument. -/
theorem sharp_power (ht : 0 < t) (hK : 0 ≤ K) (hν : ν < 1) :
    ∃ q₀ M : ℝ, 0 < q₀ ∧ 0 ≤ M ∧ ∀ F : ℝ → ℝ → ℝ → ℝ, Sharp F κ t K →
      ∀ r h : ℝ, 0 < r → 0 < h → h ≤ q₀*r → F r (κ*r) h ≤ M*(h/r)^ν := by
  obtain ⟨L,hL,hl⟩ := log_power hν
  refine ⟨min t 1,K*L,lt_min ht zero_lt_one,by positivity,?_⟩
  intro F hs r h hr hh hu
  have h₀ := div_pos hh hr
  obtain ⟨ha,hb⟩ := le_min_iff.mp ((div_le_iff₀ hr).mpr hu)
  have hf := hs r (h/r) hr h₀ ha
  rw [div_mul_cancel₀ h hr.ne',mul_assoc] at hf
  rw [mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_left (hl _ h₀ hb) hK)

theorem Sharp.power (ht : 0 < t) (hK : 0 ≤ K) (hs : Sharp F κ t K) (hν : ν < 1) :
    Power F κ ν := by
  obtain ⟨q₀,M,hq,hM,ha⟩ := sharp_power (κ := κ) ht hK hν
  exact ⟨q₀,M,hq,hM,ha F hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
