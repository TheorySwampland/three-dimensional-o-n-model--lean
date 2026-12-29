module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Error

/-! The second moment of the deterministic window error is
uniform in the fine width. This controls the same coarse reader
as in the first moment approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair.Single

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Band.Tree (combine)
open Letter.Bump (unit unit_nonneg)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {ξ : ℝ}

theorem window_error (h : IsFreeBoundaryState betaChi ν) (f : RealTest)
    (he : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {z : ℝ}, |multiplier ν m l z| ≤ 2 →
      ∀ j : Fin 2, (∫ σ, (Draw.target 0 l m (flat ν l) z (stencil m f) j 0 σ -
        multiplier ν m l z * field ν 0 (combine m l) f j 0 σ)^2 ∂ν.toMeasure) ≤ ξ := by
  let η := Real.sqrt ξ / 2
  have hp : 0 < η := half_pos (Real.sqrt_pos.mpr he)
  filter_upwards [approximate f hp] with m hm
  intro l z hz j
  let w := fun x => stair ν l m f x - window ν (combine m l) f x
  have hw (x : Site) (hx : x ∈ box (combine m l)) : |w x| ≤ unit ν (combine m l) 1 * η := by
    have hu := unit_nonneg ν (combine m l) zero_le_one
    unfold w
    rw [stair,window,← mul_sub,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hm l x hx) hu
  simp_rw [difference h,mul_pow]
  rw [integral_const_mul]
  have hb := second h (FreeExterior.full h (move (center 0 (combine m l) 0) _)) hp.le hw j
  refine (mul_le_mul (sq_le_sq.mpr (hz.trans (le_abs_self _))) hb
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,show 2 * η = Real.sqrt ξ from mul_div_cancel₀ _ two_ne_zero,Real.sq_sqrt he.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair.Single
