module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The required deterministic contraction before the independent
letter noises are restored. Fix the allowed intensity error before
choosing any auxiliary windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

open MeasureTheory
open Draw (Stable variation)
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype I] [Fintype A] {T : (I → ℝ) → Law A} {lo K : ℝ}

theorem tolerance (M : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε*M ≤ 1/64 := by
  refine ⟨(1/64)/(|M|+1),by positivity,?_⟩
  have ht : M ≤ |M| + 1 := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1/64)/(|M|+1))).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem step (h : Stable T K) (hl : 0 < lo) (M U : ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∀ J : Type, ∀ [Fintype J], ∃ ξ : ℝ, 0 < ξ ∧
    ∀ {π : State} {X Y Z : Ω → Slot I J → ℝ} {a b d : ℝ},
      lo ≤ a → lo ≤ b → (a-b)^2 ≤ M*d^2 →
      Continuous X → Continuous Y → Continuous Z →
      (∫ σ, power (Z σ) ∂π.toMeasure) ≤ U →
      (∫ σ, (energy (Z σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2 →
      (∫ σ, ‖Y σ-Z σ‖^2 ∂π.toMeasure) ≤ (t^2)^2 →
      (∫ σ, ‖X σ-a • Y σ‖^2 ∂π.toMeasure) ≤ ξ*d^2 →
      (∫ σ, variation (table J t T (X σ)) (table J t T (b • Y σ)) ^ 2 ∂π.toMeasure) ≤
        d^2/16 := by
  obtain ⟨ε,he,he'⟩ := tolerance M
  obtain ⟨t₀,h₀,hu⟩ := small K U hl he
  refine ⟨min t₀ 1,lt_min h₀ one_pos,?_⟩
  intro t ht ht' J _
  have hr := stable J h ht (ht'.trans (min_le_right _ _))
  let L := K * ((1+t⁻¹)/t * Fintype.card (Slot I J))
  obtain ⟨ξ,hξ,hξ'⟩ := tolerance (L^2)
  refine ⟨ξ,hξ,?_⟩
  intro π X Y Z a b d ha hb hd hx hy hz hp hq hv hw
  have hs := slow h hl ht (hu t ht (ht'.trans (min_le_left _ _))) hz hy hp hq hv
  refine (pair hr hs ha hb he.le hd hx hy hw).trans ?_
  have hcost : 2*L^2*ξ+2*ε*M ≤ 1/16 := by linarith only [he',hξ']
  exact (mul_le_mul_of_nonneg_right hcost (sq_nonneg d)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
