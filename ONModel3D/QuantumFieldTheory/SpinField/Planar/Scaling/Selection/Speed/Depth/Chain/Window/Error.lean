module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single.Error
import Mathlib.Tactic.Linarith

/-! The deterministic window error and the calibration tolerance are uniform in the free test measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window

open MeasureTheory StatisticalMechanics Critical Filter
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Layer.Match.Stair
open Recovery.Letter.Bump (unit unit_nonneg)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {ξ lo : ℝ}

theorem window_error (h : IsFreeBoundaryState betaChi ν) (f : RealTest)
    (he : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ {π : State} {l : ℕ} {z : ℝ},
      FreeExterior π (move (center 0 (combine m l) 0) (box (combine m l))) →
      |multiplier ν m l z| ≤ 2 →
      ∀ j : Fin 2, (∫ σ, (Draw.target 0 l m (flat ν l) z (stencil m f) j 0 σ -
        multiplier ν m l z * field ν 0 (combine m l) f j 0 σ)^2 ∂π.toMeasure) ≤ ξ := by
  let η := Real.sqrt ξ / 2
  have hp : 0 < η := half_pos (Real.sqrt_pos.mpr he)
  filter_upwards [approximate f hp] with m hm
  intro π l z hπ hz j
  let w := fun x => stair ν l m f x - window ν (combine m l) f x
  have hw (x : Site) (hx : x ∈ box (combine m l)) : |w x| ≤ unit ν (combine m l) 1 * η := by
    have hu := unit_nonneg ν (combine m l) zero_le_one
    unfold w
    rw [stair,window,← mul_sub,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hm l x hx) hu
  simp_rw [difference h,mul_pow]
  rw [integral_const_mul]
  have hb := second h hπ hp.le hw j
  refine (mul_le_mul (sq_le_sq.mpr (hz.trans (le_abs_self _))) hb
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,show 2 * η = Real.sqrt ξ from mul_div_cancel₀ _ two_ne_zero,Real.sq_sqrt he.le]

theorem budget (hlo : 0 < lo) (hi : ℝ) (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {π : State} {c s : ℝ} {F G H : Ω → ℝ},
      c ∈ Set.Icc lo hi → s ∈ Set.Icc (1/2:ℝ) 2 →
      Continuous F → Continuous G → Continuous H →
      (∫ σ, (F σ - c * G σ)^2 ∂π.toMeasure) ≤ η →
      (∫ σ, (G σ - s * H σ)^2 ∂π.toMeasure) ≤ η →
      (∫ σ, ((c*s)⁻¹ * F σ - H σ)^2 ∂π.toMeasure) ≤ ξ := by
  let η := (lo/2)^2 * ξ / (2+2*hi^2)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro π c s F G H hc hs hf hg hh h₁ h₂
  have hcs : lo/2 ≤ c*s := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hc.1 hs.1 (by norm_num) (hlo.le.trans hc.1)
  have hp := (half_pos hlo).trans_le hcs
  have hi₁ : Integrable (fun σ => 2 * (F σ - c * G σ)^2) π.toMeasure :=
    (((hf.sub (hg.const_mul c)).pow 2).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi₂ : Integrable (fun σ => 2*c^2 * (G σ - s * H σ)^2) π.toMeasure :=
    (((hg.sub (hh.const_mul s)).pow 2).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (mul_le_mul_iff_right₀ (show 0 < (c*s)^2 by positivity)).mp ?_
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hi₁.add hi₂) (.of_forall fun σ => ?_)).trans ?_
  · rw [← mul_pow,mul_sub,mul_inv_cancel_left₀ hp.ne',Pi.add_apply]
    linarith only [sq_nonneg ((F σ - c * G σ) - c * (G σ - s * H σ))]
  rw [integral_add' hi₁ hi₂,integral_const_mul,integral_const_mul]
  have hb := pow_le_pow_left₀ (hlo.le.trans hc.1) hc.2 2
  calc
    _ ≤ 2*η + (2*hi^2)*η := add_le_add
      (mul_le_mul_of_nonneg_left h₁ zero_le_two)
      (mul_le_mul_of_nonneg_left h₂ (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two) hη.le))
    _ = (lo/2)^2 * ξ := by
      rw [← add_mul]
      exact mul_div_cancel₀ _ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hlo).le hcs 2) hξ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window
