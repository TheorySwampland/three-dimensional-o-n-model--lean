module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Step
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FieldSimp

/-! The intensity comparison also bounds the actual directional
derivative on a positive ray. The pointwise majorant is common
to every output letter and survives differentiation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open MeasureTheory Filter Recovery.Layer.Match
open Normalize (Slot)
open UniqueCFT.Report (Law)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Topology

variable {A : Type} [Fintype A]

private theorem radial_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → Law A} {b p : ℝ} {x : E} (a : A)
    (hd : Differentiable ℝ (fun y => (T y).mass a))
    (h : ∀ t : ℝ, 0 < t → Draw.variation (T (x + t • x)) (T x) ^ 2 ≤ p*(t*b)^2) :
    (fderiv ℝ (fun y => (T y).mass a) x x)^2 ≤ p*b^2 := by
  have hs : HasDerivAt (fun t : ℝ => (T (x+t • x)).mass a)
      (fderiv ℝ (fun y => (T y).mass a) x x) 0 :=
    (hd x).hasFDerivAt.hasLineDerivAt x
  have ht : Tendsto (fun t : ℝ => t⁻¹ * ((T (x+t • x)).mass a - (T x).mass a)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun y => (T y).mass a) x x)) := by
    simpa only [zero_add,zero_smul,add_zero,smul_eq_mul] using hs.tendsto_slope_zero_right
  apply le_of_tendsto (ht.pow 2)
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
  have he : |(T (x+t • x)).mass a - (T x).mass a| ≤ Draw.variation (T (x+t • x)) (T x) :=
    Finset.single_le_sum (f := fun j => |(T (x+t • x)).mass j - (T x).mass j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hu := (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (h t ht)
  rw [sq_abs] at hu
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
  field_simp

variable {I J : Type} [Fintype I] [Fintype J]
    {T : (I → ℝ) → Law A} {π : State} {Y : SpinConfiguration 2 → Slot I J → ℝ}
    {t ε lo hi b : ℝ}

theorem radial (hs : Normalize.Radial.Slow T π Y lo t (ε^2))
    (hlo : 0 < lo) (hb : b ∈ Set.Icc lo hi) (hε : 0 ≤ ε) (a : A)
    (hd : Differentiable ℝ (fun x => (Normalize.table J t T x).mass a))
    (hc : Continuous (fderiv ℝ (fun x => (Normalize.table J t T x).mass a)))
    (hy : Continuous Y) :
    (∫ σ, |fderiv ℝ (fun x => (Normalize.table J t T x).mass a) (b • Y σ) (b • Y σ)|
      ∂π.toMeasure) ≤ ε * hi := by
  let Z := fun σ => b • Y σ
  let D := fderiv ℝ (fun x => (Normalize.table J t T x).mass a)
  obtain ⟨p,hp,he,h⟩ := hs.bound
  have hb₀ := hlo.trans_le hb.1
  have ht (σ : SpinConfiguration 2) : (D (Z σ) (Z σ))^2 ≤ p σ * b^2 := by
    apply radial_point a hd
    intro r hr
    have hh := h (b + r*b) b (hb.1.trans (le_add_of_nonneg_right (mul_pos hr hb₀).le)) hb.1 σ
    simpa only [Z,add_smul,add_sub_cancel_left,smul_smul] using hh
  have hu : (∫ σ, (D (Z σ) (Z σ))^2 ∂π.toMeasure) ≤ (ε*b)^2 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((hp.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const (b^2))
      (.of_forall ht)).trans ?_
    rw [integral_mul_const,mul_pow]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have hz : Continuous Z := hy.const_smul b
  have hD : Continuous (fun σ => D (Z σ) (Z σ)) := (hc.comp hz).clm_apply hz
  have hh := weighted_first π.toMeasure (fun _ => (1:ℝ)) _ continuous_const hD
    (fun _ => zero_le_one) zero_le_one (mul_nonneg hε hb₀.le) (by simp)
    (by simpa only [one_mul] using hu)
  simpa only [one_mul] using hh.trans ((one_mul (ε*b)).trans_le
    (mul_le_mul_of_nonneg_left hb.2 hε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
