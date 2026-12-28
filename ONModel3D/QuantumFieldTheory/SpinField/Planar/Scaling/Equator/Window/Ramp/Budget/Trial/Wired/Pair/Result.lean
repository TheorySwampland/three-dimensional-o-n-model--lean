module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Rejoin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Absorbing the ordinary return at a larger wired box -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Arrival (visit)

variable {ν : State} {α C K ε : ℝ}

theorem step (h : Growth ν α C) (hK : 0 < K) (hp : Port.Bound ν K)
    (he : 0 < ε) : ∃ B : ℝ, Step ν 8 4096 B ε := by
  obtain ⟨B,_,hb⟩ := rejoin h hK hp he
  refine ⟨B,fun s d hs hd => ?_⟩
  filter_upwards [hb s d hs hd.le] with N hN
  have hx : none ∉ inner (8*s) N := by simp [inner]
  exact hN.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Hit.bound (graph d N) (inner (8*s) N) none hx) he.le))

theorem of_port (h : Growth ν α C) (hK : 0 < K) (hp : Port.Bound ν K) :
    ∃ H : ℝ, 0 < H ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.SecondRate ν o s d H := by
  have hc : 0 < C * ((8:ℕ):ℝ)^2 := mul_pos h.constant_pos (by positivity)
  have he := div_pos (by norm_num : (0:ℝ) < 1/2) hc
  obtain ⟨B,hb⟩ := step h hK hp he
  exact of_step h (by decide) (by decide) he.le (div_mul_cancel₀ _ hc.ne').le hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
