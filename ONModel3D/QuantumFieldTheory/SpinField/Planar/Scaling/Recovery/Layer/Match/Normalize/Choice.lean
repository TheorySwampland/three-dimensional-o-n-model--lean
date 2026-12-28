module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Transfer
import Mathlib.Tactic.Linarith

/-! A uniform auxiliary energy tolerance can be fixed before the
number of probes. The accuracy of the spatial discretization may
then depend on this number. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open MeasureTheory
open UniqueCFT.Report (Law)
open Draw (Stable variation)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype I] [Fintype A] {T : (I → ℝ) → Law A}
    {K lo hi m M s₀ s₁ η : ℝ}

def Choice (T : (I → ℝ) → Law A) (lo hi s₀ s₁ M η t : ℝ) : Prop :=
  ∀ J : Type, ∀ [Fintype J], ∃ ξ : ℝ, 0 < ξ ∧
    ∀ {π : State} {c s : ℝ} {X Y : Ω → Slot I J → ℝ},
      c ∈ Set.Icc lo hi → s ∈ Set.Icc s₀ s₁ →
      Continuous X → Continuous Y →
      (∫ σ, power (X σ) ∂π.toMeasure) ≤ M →
      (∫ σ, (energy (X σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2 →
      (∀ d, (∫ σ, |Y σ d - s*X σ d| ∂π.toMeasure) ≤ ξ) →
      (∫ σ, variation (table J t T (c • Y σ)) (T (main (X σ))) ∂π.toMeasure) ≤ η

theorem choose (h : Stable T K) (hm : 0 ≤ M) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (he : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Choice T lo hi s₀ s₁ M η t := by
  have hh := hlo.trans_le hhi
  obtain ⟨t,ht,hb,hc⟩ := regularization h hm (mul_pos hlo hs₀)
    (mul_le_mul hhi hs₁ hs₀.le hh.le) (half_pos he)
  refine ⟨t,ht,hb,?_⟩
  intro J _
  have hG := stable J h ht hb
  obtain ⟨ξ,hξ,hq⟩ := Draw.precision (Slot I J) (mul_nonneg hG.nonneg hh.le) he
  refine ⟨ξ,hξ,?_⟩
  intro π c s X Y h₁ h₂ hx hy hp hE hd
  have ha : c*s ∈ Set.Icc (lo*s₀) (hi*s₁) :=
    ⟨mul_le_mul h₁.1 h₂.1 hs₀.le (hlo.le.trans h₁.1),
      mul_le_mul h₁.2 h₂.2 (hs₀.le.trans h₂.1) hh.le⟩
  exact (transfer h hG (hlo.le.trans h₁.1) h₁.2 hx hy (hc ha hx hp hE) hd).trans
    (by linarith only [hq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
