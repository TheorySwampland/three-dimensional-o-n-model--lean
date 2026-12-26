module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Upper
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Exterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Period
import Mathlib.Tactic

/-! The finite-cylinder concentration threshold needed to recover the vacuum radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law)

variable {μ ε : ℝ}

def Typical (N : ℕ+) (β μ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ+ => (L.val : ℝ)^d N *
    (Periodic.law N L β (2 * L.val)).real {σ | ε ≤ |‖PhaseDiagram.torusMean σ‖ - μ|})
      widths (𝓝 0)

theorem damped (N : ℕ+) (A : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L => (L.val : ℝ)^d N * (A * Real.exp (-b * L.val))) widths (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d N) b hb).comp
    (Chart.width_limit.mono_left widths_le)).const_mul A
  rw [mul_zero] at h
  exact h.congr fun L => mul_left_comm _ _ _

theorem Typical.of_exponential
    (h : ∀ ε : ℝ, 0 < ε → ∃ A b : ℝ, 0 < b ∧ ∀ᶠ L in widths,
      (Periodic.law N L β (2 * L.val)).real {σ | ε ≤ |‖PhaseDiagram.torusMean σ‖ - μ|} ≤
        A * Real.exp (-b * L.val)) : Typical N β μ := by
  intro ε he
  obtain ⟨A,b,hb,hA⟩ := h ε he
  refine squeeze_zero' (.of_forall (fun L => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg)) ?_ (damped N A hb)
  exact hA.mono fun L hL => mul_le_mul_of_nonneg_left hL
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem Typical.of_powers
    (h : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, Tendsto (fun L : ℕ+ => (L.val : ℝ)^n *
      (Periodic.law N L β (2 * L.val)).real {σ | ε ≤ |‖PhaseDiagram.torusMean σ‖ - μ|})
        widths (𝓝 0)) : Typical N β μ := by
  intro ε he
  refine squeeze_zero' (.of_forall (fun L => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg)) ?_ (h ε he N.val)
  filter_upwards with L
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos)
    (by unfold d; linarith only [width_pos N])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
