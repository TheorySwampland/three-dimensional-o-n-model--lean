module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Calibration in mean. The cutoff is used only in the proof of
the bound. The probability table used for sampling stays unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open MeasureTheory
open UniqueCFT.Report (Law)
open Draw (Stable variation)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {t c lo hi K R M : ℝ} {T : (I → ℝ) → Law A}
    {π : State} {X : Ω → Slot I J → ℝ}

omit [Fintype J] in
theorem continuous_power (h : Continuous X) : Continuous fun σ => power (X σ) :=
  continuous_finsetSum _ fun _ _ => ((continuous_apply _).comp h).pow 2

omit [Fintype I] in
theorem continuous_energy (h : Continuous X) : Continuous fun σ => energy (X σ) :=
  (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((continuous_apply _).comp h).pow 2).div_const _

private theorem average {f g : Ω → ℝ} (hf : Integrable f π.toMeasure)
    (hg : Integrable g π.toMeasure) (K R t lo hi : ℝ) :
    (∫ σ, 2/R^2 * f σ + K*R * cost t lo hi (f σ) (g σ) ∂π.toMeasure) =
      2/R^2 * (∫ σ, f σ ∂π.toMeasure) +
        K*R * cost t lo hi (∫ σ, f σ ∂π.toMeasure) (∫ σ, g σ ∂π.toMeasure) := by
  have h : Integrable (fun σ => t*f σ + g σ/t) π.toMeasure :=
    (hf.const_mul t).add (hg.div_const t)
  have h' : Integrable (fun σ => t/lo + hi*(t*f σ + g σ/t)) π.toMeasure :=
    (integrable_const _).add (h.const_mul _)
  rw [cost,show (fun σ => 2/R^2 * f σ + K*R * cost t lo hi (f σ) (g σ)) =
    (fun σ => 2/R^2 * f σ + K*R * (t/lo + hi*(t*f σ + g σ/t))) from rfl,
    integral_add (hf.const_mul _) (h'.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) (h.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_add (hf.const_mul _) (hg.div_const _),
    integral_const_mul,integral_div]

theorem mean (h : Stable T K) (ht : 0 < t) (hb : t ≤ 1)
    (hl : 0 < lo) (hc : c ∈ Set.Icc lo hi) (hR : 0 < R)
    (hx : Continuous X) (hp : (∫ σ, power (X σ) ∂π.toMeasure) ≤ M)
    (he : (∫ σ, (energy (X σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2) :
    (∫ σ, variation (table J t T (c • X σ)) (T (main (X σ))) ∂π.toMeasure) ≤
      2/R^2 * M + K*R * cost t lo hi M (t^2) := by
  let f := fun σ => power (X σ)
  let g := fun σ => |energy (X σ)-1|
  have hf := continuous_power hx
  have hg : Continuous g := ((continuous_energy hx).sub (continuous_const (y := (1:ℝ)))).abs
  have hm : Continuous fun σ => main (X σ) :=
    continuous_pi fun _ => (continuous_apply _).comp hx
  have hT := stable J h ht hb
  have hv : Continuous (fun σ => variation (table J t T (c • X σ)) (T (main (X σ)))) :=
    continuous_finsetSum _ fun a _ =>
      (((hT.continuous a).comp (hx.const_smul c)).sub ((h.continuous a).comp hm)).abs
  have hi : Continuous fun σ => 2/R^2 * f σ + K*R * cost t lo hi (f σ) (g σ) :=
    (continuous_const.mul hf).add (continuous_const.mul (continuous_const.add
      (continuous_const.mul ((continuous_const.mul hf).add (hg.div_const t)))))
  have he' : (∫ σ, g σ ∂π.toMeasure) ≤ t^2 := by
    have ho := (le_abs_self _).trans
      (pair_bound (π := π) hg (continuous_const (y := (1:ℝ))) (sq_nonneg t) zero_le_one
        (by simpa only [g,sq_abs] using he) (by simp))
    simpa only [mul_one] using ho
  refine (integral_mono (hv.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun σ =>
      point h ht hl hc hR (X σ))).trans ?_
  rw [average (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hh := hl.trans_le (hc.1.trans hc.2)
  exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hp ht.le)
        (div_le_div_of_nonneg_right he' ht.le)) hh.le)) (mul_nonneg h.nonneg hR.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
