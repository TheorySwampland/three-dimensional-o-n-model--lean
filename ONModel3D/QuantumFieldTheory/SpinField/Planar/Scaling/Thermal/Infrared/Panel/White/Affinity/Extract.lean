module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Spatial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import ONModel3D.StatisticalMechanics.LayerBridge.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition

/-! Use the actual finite reference both in the posterior and in the product reading of its two supporting tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Window
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift
open LayerBridge.Surface Relay.Angle

theorem extract (b : Length.Band) {r n : ℕ} {o x : Site}
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hx : x ∈ move o (box n)) :
    let Λ := move o (box (128*n))
    let μ := Spatial.reference b n o
    let U := move x (box r)
    let V := Λ \ move x (box (n-1))
    ∃ F G : Pair, Test U V F ∧ Test U V G ∧
      (∀ σ τ, F σ τ ≤ 1) ∧ (∀ σ τ, G σ τ ≤ 1) ∧
      (∀ σ τ, ∀ t : ℝ, 0 ≤ t → t * F σ τ + G σ τ ≤ (Real.sqrt t - 1)^2) ∧
      (∫ σ, Relay.Distance.square.score b μ (move o (box (2*n))) U σ ∂μ.toMeasure) =
        (∫ σ, F σ σ ∂μ.toMeasure) + ∫ σ, ∫ τ, G σ τ ∂μ.toMeasure ∂μ.toMeasure := by
  intro Λ μ U V
  let D := move o (box (2*n))
  have hc : U ⊆ D := Relay.Distance.inner hn hx
  have hlim := Prediction.gap_le.mpr hx
  have h₁ : neighborhood D ⊆ Λ :=
    (Prediction.surround o _).trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have h₂ : neighborhood U ⊆ Λ :=
    (Prediction.surround x _).trans (Prediction.move_inside (by omega))
  have h₃ : move x (box (n-1)) ⊆ D := Prediction.move_inside (by omega)
  have h₄ : neighborhood D \ D ⊆ V := by
    intro i hi
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨h₁ h,fun hi => k (h₃ hi)⟩
  have hu : InRegion (b:ℝ) D μ := by
    intro E he
    have he' := Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors he
    exact updates_iff.mpr (integral_resample_of_interior b (he'.trans h₁) 0 XY.aligned)
  have hi : Invariant (b:ℝ) μ U := Invariant.local_free _ h₂
  refine ⟨score (b:ℝ) μ D U slope,score (b:ℝ) μ D U intercept,
    test hi hc h₄ slope_continuous,test hi hc h₄ intercept_continuous,?_,?_,?_,loss hi hu hc⟩
  · intro σ τ
    exact sub_le_self _ (div_nonneg zero_le_one (Real.sqrt_nonneg _))
  · intro σ τ
    exact sub_le_self _ (Real.sqrt_nonneg _)
  intro σ τ t ht
  exact tangent (signAverage_pos _ _ _ _ _ _) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
