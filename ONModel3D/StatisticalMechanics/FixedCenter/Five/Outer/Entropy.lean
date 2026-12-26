module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Log

/-! Bound exterior averages of conditional pressures without choosing a family of optimal plans. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


variable [DecidableEq V] {D t : ℝ}

theorem exp_compare (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t)
    (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) :
    (∫ η, Real.exp (P.gain f (P.total η)) ∂P.γ) ≤ Real.exp (P.pressure f + D*t^2*Fintype.card V) := by
  let B := D*t^2*Fintype.card V
  have hc := (P.gain_cont hf hp).comp P.total_cont
  have h₁ := (P.w_cont.mul hc.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
    (μ := prior V N)
  have h₂ := ((P.lift_cont hf).mul (continuous_const (y := Real.exp B))).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := prior V N)
  have hu : (∫ η, P.w η * Real.exp (P.gain f (P.total η)) ∂prior V N) ≤
      ∫ η, P.lift f η * Real.exp B ∂prior V N := by
    apply integral_mono_ae h₁ h₂
    filter_upwards [Moment.ae_box P.axes] with η hd
    change (Real.exp (P.out η) * mass (P.total η) (P.positive (P.total η))) *
      Real.exp (P.gain f (P.total η)) ≤ P.lift f η * Real.exp B
    rw [← P.exp_gain hf hp η,mul_right_comm (P.lift P.common η),lift,
      mul_assoc (Real.exp (P.out η)) (mass (P.total η) (P.common (P.total η)))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (P.tilt_le hn ht hs hd) (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [P.integral_γ,Real.exp_add,P.exp_pressure hf hp,div_mul_eq_mul_div]
  rw [integral_mul_const] at hu
  exact (div_le_div_of_nonneg_right hu P.Z_pos.le).trans
    (div_le_div_of_nonneg_left (mul_pos (P.lift_integral_pos hf hp) (Real.exp_pos _)).le
      P.part_pos P.part_le)

theorem compare (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t)
    (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) :
    (∫ η, P.gain f (P.total η) ∂P.γ) ≤ P.pressure f + D*t^2*Fintype.card V :=
  jensen (P.int_of_cont (P.gain_cont hf hp)) (P.int_of_cont (P.gain_cont hf hp).rexp)
    (P.exp_compare hn ht hs hf hp)

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
