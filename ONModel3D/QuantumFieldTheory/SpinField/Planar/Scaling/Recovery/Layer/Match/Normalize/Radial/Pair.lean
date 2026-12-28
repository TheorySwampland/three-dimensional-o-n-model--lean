module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two deterministic signal tuples. The second tuple itself
serves as the radial reference. It is enough to bound the
remainder after matching the ratio of the two amplitudes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

open MeasureTheory
open Draw (Stable variation variation_triangle)
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
  {T : (I → ℝ) → Law A} {K t lo M ε a b ξ d : ℝ}
  {π : State} {X Y : Ω → Slot I J → ℝ}

theorem pair (h : Stable (table J t T) K) (hs : Slow T π Y lo t ε)
    (ha : lo ≤ a) (hb : lo ≤ b) (he : 0 ≤ ε)
    (hc : (a-b)^2 ≤ M*d^2)
    (hx : Continuous X) (hy : Continuous Y)
    (hr : (∫ σ, ‖X σ - a • Y σ‖^2 ∂π.toMeasure) ≤ ξ * d^2) :
    (∫ σ, variation (table J t T (X σ)) (table J t T (b • Y σ)) ^ 2 ∂π.toMeasure) ≤
      (2 * K^2 * ξ + 2 * ε * M) * d^2 := by
  let U := table J t T
  have hv : Continuous (fun σ => variation (U (a • Y σ)) (U (b • Y σ))) :=
    continuous_finsetSum _ fun w _ =>
      (((h.continuous w).comp (hy.const_smul a)).sub
        ((h.continuous w).comp (hy.const_smul b))).abs
  have hi : Integrable (fun σ => ‖X σ-a • Y σ‖^2) π.toMeasure :=
    (((hx.sub (hy.const_smul a)).norm).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj := (hv.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := π.toMeasure)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hi.const_mul (2*K^2)).add (hj.const_mul 2)) (ae_of_all _ fun σ => ?_)).trans ?_
  · have hh := h.bound (X σ) (a • Y σ)
    rw [norm_sub_rev] at hh
    have hu := (variation_triangle (U (X σ)) (U (a • Y σ)) (U (b • Y σ))).trans
      (add_le_add hh le_rfl)
    have hn : 0 ≤ variation (U (X σ)) (U (b • Y σ)) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    change variation (U (X σ)) (U (b • Y σ)) ^ 2 ≤
      2*K^2 * ‖X σ - a • Y σ‖^2 + 2 * variation (U (a • Y σ)) (U (b • Y σ)) ^ 2
    linarith only [pow_le_pow_left₀ hn hu 2,
      sq_nonneg (K*‖X σ-a • Y σ‖ - variation (U (a • Y σ)) (U (b • Y σ)))]
  rw [integral_add' (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  have hh := (hs.square ha hb).trans (mul_le_mul_of_nonneg_left hc he)
  exact (add_le_add (mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*K^2 by positivity))
    (mul_le_mul_of_nonneg_left hh zero_le_two)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
