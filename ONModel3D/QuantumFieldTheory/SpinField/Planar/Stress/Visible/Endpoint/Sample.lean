module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation

/-!
# Angular tests supported only after filling the exterior

The sampled function on the ambient angles can ignore all angles
off a smaller region even if the original observable has infinite
support. The same exterior spin is used in the two finite graphs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian WallGate

variable {Ω A : Finset Site} {F : Observable}

theorem sample_reset (hd : DependsOn (sample Ω F) (region Ω A : Set ↥Ω)) :
    sample Ω F = sample Ω (F ∘ reset (A : Set Site)) := by
  classical
  funext z
  let w : ↥Ω → Circle := fun i => if i.val ∈ A then z i else XY.point (exterior 0 i.val)
  have he : sample Ω F z = sample Ω F w := hd fun i hi => (ite_eq_left (mem_region.mp hi)).symm
  refine he.trans (congrArg F ?_)
  funext x
  by_cases hx : x ∈ Ω
  · simp only [fillRegion, dite_eq_left hx]
    change XY.point.symm (w ⟨x, hx⟩) = _
    by_cases ha : x ∈ A
    · simp only [w, reset, Finset.mem_coe, ha, ite_true, fillRegion, dite_eq_left hx]
      rfl
    · simp only [w, reset, Finset.mem_coe, ha, ite_false, Homeomorph.symm_apply_apply]
  · by_cases ha : x ∈ A <;> simp [reset, fillRegion, hx, ha]

theorem average_sample (o : ↥Ω) (hA : A ⊆ Ω) (hf : Continuous F)
    (hd : DependsOn (sample Ω F) (region Ω A : Set ↥Ω)) :
    Twist.average (induced betaChi o A) (sample Ω F) =
      ∫ σ, F σ ∂(volumeLaw betaChi A 0 (exterior 0)).toMeasure := by
  have hg : Continuous (F ∘ reset (A : Set Site)) := hf.comp (reset_continuous _)
  have hs : DependsOn (F ∘ reset (A : Set Site)) (A : Set Site) :=
    fun _ _ h => congrArg F (reset_depends _ h)
  rw [sample_reset hd, average_induced betaChi o hA hg hs]
  have he (η : Pattern 2 A) :
      reset (A : Set Site) (fillRegion A (exterior 0) η) = fillRegion A (exterior 0) η := by
    funext x
    by_cases hx : x ∈ A <;> simp [reset, fillRegion, hx]
  change (∫ σ, (⟨_, hg⟩ : C(SpinConfiguration 2, ℝ)) σ
    ∂(volumeLaw betaChi A 0 (exterior 0)).toMeasure) =
      ∫ σ, (⟨_, hf⟩ : C(SpinConfiguration 2, ℝ)) σ
        ∂(volumeLaw betaChi A 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw, integral_volumeLaw]
  simp only [ContinuousMap.coe_mk, Function.comp_apply, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
