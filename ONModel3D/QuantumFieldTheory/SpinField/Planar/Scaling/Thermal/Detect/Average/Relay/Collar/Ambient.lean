module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg

/-! The full-state predictor has one moment bound for all free ambient
laws. The same constant passes to the full law by exhaustion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Window.Ramp.Budget.Trial.Relay (cost error signal continuous_error continuous_signal)

theorem ambient_error (ht : Current.BoundedTwist) (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ (L : ℕ) (C : ℝ), 2 ≤ L ∧ 1 ≤ C ∧
    ∀ {β : ℝ} {ν η : State} (o : Site) {l d : ℕ}, Row β ν → 1 ≤ l → L*l ≤ d →
      (8:ℝ)*d*m β ≤ 1 → FreeExterior β η (move o (box (128*d))) →
      let D := move o (box d)
      let F := move o (box l)
      (∫ σ, error β ν D F (signal β ν D F) σ ^ p ∂η.toMeasure) ≤ (C * cost ν l d)^p := by
  obtain ⟨L,C,hL,hC,h⟩ := error_finite ht p hp hp'
  refine ⟨L,C,hL,hC,?_⟩
  intro β ν η o l d hν hl hd hm hη D F
  let b : Length.Band := ⟨β,hν.band⟩
  rw [hν.state]
  rcases hη with hu | ⟨Λ,ξ,hΛ,rfl⟩
  · rw [hu.state]
    let f := error β (XY.freeState β) D F (signal β (XY.freeState β) D F)
    have hf : Continuous f := continuous_error _ _ _ _ (continuous_signal _ _ _ _)
    have ht := XY.tendsto_freeLaw hν.pos.le eventually_subset_box
    have hi := ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,hf.pow p⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht
    refine le_of_tendsto hi ?_
    filter_upwards [eventually_subset_box (move o (box (128*d)))] with n hn
    exact h b o l d hl hd hm hn XY.aligned
  exact h b o l d hl hd hm hΛ ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
