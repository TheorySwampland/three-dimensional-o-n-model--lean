module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Power

/-! A full block reading is the moment of the finite graph clock.
After summing both endpoints only the full radial clock remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (clock window)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal Classical

variable {v N i n m : ℕ} {C : ℝ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Relative (block spent_points)
open Relative.Probe (lifted_points)
open Prediction (observedSites)
open Length (g)

theorem cell_law (a b : ↥(box N)) {o : Site} (hB : block o i ⊆ box N) (m : ℕ) :
    (∫⁻ t, ENNReal.ofReal (Marked.stay (observedSites (box N) (block o i)) (t 0) ^ m)
      ∂Marked.law G 1 a b) = ENNReal.ofReal
        ((field N).power (Marked.law G 1 a b) (block o i) m) := by
  let _ := Marked.law_finite G a b zero_le_one
  rw [Relative.Clock.power,ofReal_integral_eq_lintegral_ofReal
    ((field N).integrable_power _ _ _)
    (Eventually.of_forall fun t => pow_nonneg (Relative.Clock.nonneg _ _ t) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Marked.law_bound G a b zero_le_one] with t ht
  have hh := spent_points (origin N) (observedSites (box N) (block o i)) ht.1 ht.2
  rw [lifted_points hB] at hh
  rw [← hh]

theorem panel (h : Bounds) (hm : 7 ≤ m) (ho : Odd m) :
    ∃ U > (0:ℝ), ∀ τ : Length.Band, ∀ v : ℕ, (2:ℝ)^v * Thermal.m τ ≤ 1 →
      ∀ N : ℕ, 2^v ≤ N → ∀ o : Site, block o v ⊆ box N →
        Delay.whole τ v N (fun r => ENNReal.ofReal (Marked.stay
          (observedSites (box N) (block o v)) r ^ m)) ≤
            ENNReal.ofReal (U * (clock (XY.freeState τ) v)^m) := by
  obtain ⟨U,hU,hh⟩ := uniform h.hD hm ho
  refine ⟨U * cost h,mul_pos hU (cost_pos h),?_⟩
  intro b v hv N hN o hB
  let D := observedSites (box N) (block o v)
  let X := fun r => ENNReal.ofReal (Marked.stay D r ^ m)
  have hX : Measurable X := by unfold X Marked.stay; fun_prop
  rw [mul_right_comm]
  refine average b h hv hN (mul_nonneg hU.le (pow_nonneg (Clock.clock_pos b v).le _)) hX ?_
  intro a c
  rw [cell_law b a c hB]
  apply ENNReal.ofReal_le_ofReal
  have ht := hh b v (h.record b v hv) N a c v le_rfl o hB
  rw [estimate,← mul_assoc (factor m v),mul_div_cancel₀ _ (factor_pos m v).ne',← mul_assoc] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
