module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Motion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Moment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # The imaginary infinitesimal inner product along a moving endpoint -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson Plane
open scoped ContDiff InnerProductSpace ComplexConjugate

variable {σ : Measure ℝ} {C : ℝ} {g : ℝ → ℝ}

private theorem aligned (h : σ ≤ ENNReal.ofReal C • weight q) (X Y : H q)
    (hr : ∀ᵐ x ∂weight q, (X x).im = 0 ∧ (Y x).im = 0) :
    (⟪transfer q h X,transfer q h Y⟫_ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im,L2.inner_def,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [transfer_apply q h X, transfer_apply q h Y,
    (Measure.absolutelyContinuous_of_le_smul h).ae_le hr] with x hx hy hz
  rw [hx,hy,RCLike.inner_apply,Complex.conj_eq_iff_im.mpr hz.1,map_mul,
    Complex.conj_eq_iff_im.mpr hz.2,Complex.conj_eq_iff_im.mpr hz.1]

private theorem lower (h : σ ≤ ENNReal.ofReal C • weight q) (X Y Z : H q)
    (hr : ∀ᵐ x ∂weight q, (X x).im = 0 ∧ (Z x).im = 0) (l a b m : ℝ) :
    m * (⟪transfer q h X,transfer q h (Complex.I • momentum q X)⟫_ℂ).im -
        (1+|(⟪transfer q h X,transfer q h Y⟫_ℂ).im|)*|a| ≤
      (⟪transfer q h X,transfer q h
        (m • Complex.I • momentum q X + (l • X + (a • Y + b • Z)))⟫_ℂ).im := by
  have hx := aligned h X X (hr.mono fun _ hx => ⟨hx.1,hx.1⟩)
  have hz := aligned h X Z hr
  have he (c : ℝ) (V : H q) :
      (⟪transfer q h X,transfer q h (c • V)⟫_ℂ).im =
        c * (⟪transfer q h X,transfer q h V⟫_ℂ).im := by
    have hu := (((innerSL ℂ (transfer q h X)).comp (transfer q h)).restrictScalars ℝ).map_smul c V
    exact (congrArg Complex.im hu).trans (by rw [Complex.smul_im,smul_eq_mul]; rfl)
  simp only [map_add,inner_add_right,Complex.add_im,he,hx,hz,mul_zero,add_zero,zero_add]
  let y := (⟪transfer q h X,transfer q h Y⟫_ℂ).im
  have he : |a*y| ≤ (1+|y|)*|a| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  linarith only [(abs_le.mp he).1]

theorem trajectory_deriv (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ x, g (-x) = g x) (h : σ ≤ ENNReal.ofReal C • weight q) :
    ∃ B > (0:ℝ), ∀ {M A S : ℝ → ℝ}, ContDiff ℝ 1 M → ContDiff ℝ 1 A → ContDiff ℝ 1 S →
      M 0 = 0 → A 0 = 0 → S 0 = 0 → ∃ V,
        HasDerivAt (fun t => transfer q h (trajectory q g (M t) (A t) (S t))) V 0 ∧
          deriv M 0 * energy q h g - B*|deriv A 0| ≤
            (⟪transfer q h (trajectory q g 0 0 0),V⟫_ℂ).im := by
  let X := profile q (jet q g 0 0) 0 0
  let Y := profile q (jet q g 1 0) 0 0
  let Z := profile q (jet q g 0 1) 0 0
  refine ⟨1+|(⟪transfer q h X,transfer q h Y⟫_ℂ).im|,by positivity,?_⟩
  intro M A S hm ha hs hm₀ ha₀ hs₀
  obtain ⟨δ,hδ,B,hB,hj⟩ := jet_profile hq hg hc
  have hv := (hj 0 0 (by simp) 0 (by simpa using hδ) 0).2.2 (by simp) ha₀ hs₀ ha hs
  have hp := jet_momentum hq hg hc
  have hd := phase_path hv ((hm.differentiable (by simp)) 0).hasDerivAt hm₀
    (by rw [ha₀,hs₀]; exact hp)
  rw [ha₀,hs₀] at hd
  refine ⟨_,((transfer q h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd,?_⟩
  rw [trajectory_zero]
  exact lower h X Y Z (jet_real hq hg hc he) _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
