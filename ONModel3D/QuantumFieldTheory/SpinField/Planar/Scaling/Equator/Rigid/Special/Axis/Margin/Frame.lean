module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Amplitude
import Mathlib.Tactic.Ring

/-! Joint spectral action of a displaced and rotated boost. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial boost)

variable {σ : Measure EnergyPoint} {G : Point 2 → ℝ} (h : Law G σ) (hr : Radial G)

private theorem continuous_null (t : ℝ) : Continuous (Turn.null t) := by
  unfold Turn.null
  fun_prop

private theorem null_neg (t : ℝ) (z : EnergyPoint) : Turn.null (-t) z = -Turn.null t z := by
  unfold Turn.null
  ring

def frameAction (θ t : ℝ) : Lp ℂ 2 σ →ₗᵢ[ℂ] Lp ℂ 2 σ :=
  (pullback (Turn.pull_preserving h hr θ)).comp (phase (Turn.null t) (continuous_null t))

def frameInverse (θ t : ℝ) : Lp ℂ 2 σ →ₗᵢ[ℂ] Lp ℂ 2 σ :=
  (phase (fun z => -Turn.null t z) (continuous_null t).neg).comp
    (pullback (Turn.push_preserving h hr θ))

def boostAction (s : ℝ) : Lp ℂ 2 σ →ₗᵢ[ℂ] Lp ℂ 2 σ :=
  pullback (Turn.boost_preserving h hr s)

theorem frameAction_apply (θ t : ℝ) (X : Lp ℂ 2 σ) :
    ⇑(frameAction h hr θ t X) =ᵐ[σ] fun z =>
      Boost.wave (Turn.null t (Turn.pull θ z)) * X (Turn.pull θ z) := by
  have hp := Turn.pull_preserving h hr θ
  exact (pullback_apply hp (phase (Turn.null t) (continuous_null t) X)).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (phase_apply (Turn.null t) (continuous_null t) X))

theorem frameInverse_apply (θ t : ℝ) (X : Lp ℂ 2 σ) :
    ⇑(frameInverse h hr θ t X) =ᵐ[σ] fun z =>
      Boost.wave (Turn.null (-t) z) * X (Turn.push θ z) := by
  let Y := pullback (Turn.push_preserving h hr θ) X
  change ⇑(phase (fun z => -Turn.null t z) (continuous_null t).neg Y) =ᵐ[σ] _
  filter_upwards [phase_apply (fun z => -Turn.null t z) (continuous_null t).neg Y,
    pullback_apply (Turn.push_preserving h hr θ) X] with z h₁ h₂
  change Y z = X (Turn.push θ z) at h₂
  rw [h₁, h₂, null_neg]

theorem boostAction_apply (s : ℝ) (X : Lp ℂ 2 σ) :
    ⇑(boostAction h hr s X) =ᵐ[σ] fun z => X (boost 0 s z) :=
  pullback_apply (Turn.boost_preserving h hr s) X

theorem frame_leftInverse (θ t : ℝ) :
    Function.LeftInverse (frameInverse h hr θ t) (frameAction h hr θ t) := by
  intro X
  let P := pullback (Turn.pull_preserving h hr θ)
  let Q := pullback (Turn.push_preserving h hr θ)
  let F := phase (σ := σ) (Turn.null t) (continuous_null t)
  let V := phase (σ := σ) (fun z => -Turn.null t z) (continuous_null t).neg
  change V (Q (P (F X))) = X
  have hi : Function.LeftInverse Q P :=
    pullback_leftInverse (Turn.pull_preserving h hr θ) (Turn.push_preserving h hr θ)
      (Turn.pull_push θ)
  exact (congrArg V (hi (F X))).trans (phase_leftInverse (Turn.null t) (continuous_null t) X)

theorem frame_rightInverse (θ t : ℝ) :
    Function.RightInverse (frameInverse h hr θ t) (frameAction h hr θ t) := by
  intro X
  let P := pullback (Turn.pull_preserving h hr θ)
  let Q := pullback (Turn.push_preserving h hr θ)
  let F := phase (σ := σ) (Turn.null t) (continuous_null t)
  let V := phase (σ := σ) (fun z => -Turn.null t z) (continuous_null t).neg
  change P (F (V (Q X))) = X
  have hi : Function.RightInverse Q P :=
    pullback_rightInverse (Turn.pull_preserving h hr θ) (Turn.push_preserving h hr θ)
      (Turn.push_pull θ)
  exact (congrArg P (phase_rightInverse (Turn.null t) (continuous_null t) (Q X))).trans (hi X)

theorem conjugatedBoost_apply (θ t s : ℝ) (X : Lp ℂ 2 σ) :
    ⇑(frameAction h hr θ t (boostAction h hr s (frameInverse h hr θ t X))) =ᵐ[σ] fun z =>
      Boost.wave (Turn.null t (Turn.pull θ z) + Turn.null (-t) (boost 0 s (Turn.pull θ z))) *
        X (Turn.push θ (boost 0 s (Turn.pull θ z))) := by
  let Y := frameInverse h hr θ t X
  let Z := boostAction h hr s Y
  have hp := Turn.pull_preserving h hr θ
  have hb := Turn.boost_preserving h hr s
  change ⇑(frameAction h hr θ t Z) =ᵐ[σ] _
  filter_upwards [frameAction_apply h hr θ t Z,
    hp.quasiMeasurePreserving.ae_eq_comp (boostAction_apply h hr s Y),
    (hb.comp hp).quasiMeasurePreserving.ae_eq_comp (frameInverse_apply h hr θ t X)] with z h₁ h₂ h₃
  change Z (Turn.pull θ z) = Y (boost 0 s (Turn.pull θ z)) at h₂
  change Y (boost 0 s (Turn.pull θ z)) = Boost.wave (Turn.null (-t) (boost 0 s (Turn.pull θ z))) * _ at h₃
  rw [h₁, h₂, h₃, ← mul_assoc, ← Boost.wave_add]
  rfl

theorem conjugatedBoost_transform (θ t s : ℝ) (X : Lp ℂ 2 σ) (w : Boost.Event → ℝ)
    (hX : ⇑X =ᵐ[σ] fun z => ∫ p, (w p : ℂ) * Boost.wave (Turn.origin p z)) :
    ⇑(frameAction h hr θ t (boostAction h hr s (frameInverse h hr θ t X))) =ᵐ[σ] fun z =>
      ∫ p, (w p : ℂ) * Boost.wave (Turn.phase θ t s p z) := by
  let P := Turn.pull_preserving h hr θ
  let B := Turn.boost_preserving h hr s
  let Q := Turn.push_preserving h hr θ
  filter_upwards [conjugatedBoost_apply h hr θ t s X,
    (Q.comp (B.comp P)).quasiMeasurePreserving.ae_eq_comp hX] with z hz hf
  let z' := Turn.push θ (boost 0 s (Turn.pull θ z))
  change X z' = ∫ p, (w p : ℂ) * Boost.wave (Turn.origin p z') at hf
  rw [hz, hf, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change Boost.wave (Turn.null t (Turn.pull θ z) + Turn.null (-t) (boost 0 s (Turn.pull θ z))) *
    ((w p : ℂ) * Boost.wave (Turn.origin p z')) = (w p : ℂ) * Boost.wave (Turn.phase θ t s p z)
  rw [Turn.phase_frequency, Boost.wave_add
    (Turn.null t (Turn.pull θ z) + Turn.null (-t) (boost 0 s (Turn.pull θ z))) (Turn.origin p z')]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
