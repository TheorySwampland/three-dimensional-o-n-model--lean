module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

public import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.StatisticalMechanics.FiniteDLR

/-! The actual Gibbs kernel erases an entire finite chamber. It
retains the outer rim and any previously read exterior spins. All
statements hold for arbitrary measurable scores in the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)

variable {X Y : Reading} {A : Finset Site} {D : Set Site}

def refresh (A : Finset Site) (X : Reading) (σ : Spin) :=
  ∫ τ, X τ ∂(updateLaw betaChi A σ).toMeasure

theorem refresh_valid (A : Finset Site) (hx : Valid X) : Valid (refresh A X) := by
  refine ⟨(hx.1.stronglyMeasurable.integral_kernel
    (κ := specification 2 betaChi A)).measurable,fun σ => ⟨?_,?_⟩⟩
  · exact integral_nonneg fun τ => (hx.2 τ).1
  have ht := integral_mono (hx.int (updateLaw betaChi A σ).toMeasure)
    (integrable_const (1:ℝ)) fun τ => (hx.2 τ).2
  simpa [refresh] using ht

theorem refresh_fixed (hx : Valid X) (hd : DependsOn X (A : Set Site)ᶜ) :
    refresh A X = X := by
  funext σ
  rw [refresh,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill A σ).measurable.aemeasurable hx.1.aestronglyMeasurable]
  have he (η : Pattern 2 A) : X (fillRegion A σ η) = X σ := by
    refine hd fun x h => ?_
    rw [fillRegion,dite_eq_right (show x ∉ A from h)]
  simp [he]

theorem refresh_scope (A : Finset Site) (hx : Valid X) (hd : DependsOn X D) :
    DependsOn (refresh A X) ((D \ (A : Set Site)) ∪ (rim A : Set Site)) := by
  intro σ τ he
  have hf (η : Pattern 2 A) (x : Site) (h : x ∈ D ∨ x ∈ neighborhood A) :
      fillRegion A σ η x = fillRegion A τ η x := by
    by_cases hm : x ∈ A
    · simp only [fillRegion,dite_eq_left hm]
    rw [fillRegion,fillRegion,dite_eq_right hm,dite_eq_right hm]
    exact he x (h.imp (fun hx => ⟨hx,hm⟩) (fun hx => Finset.mem_sdiff.mpr ⟨hx,hm⟩))
  have hX (η : Pattern 2 A) : X (fillRegion A σ η) = X (fillRegion A τ η) :=
    hd fun _ hx => hf η _ (.inl hx)
  have hW (η : Pattern 2 A) :
      QFTModel.ONModel3D.weight betaChi A (fun x => (σ x).val) η = QFTModel.ONModel3D.weight betaChi A (fun x => (τ x).val) η := by
    rw [weight_fill,weight_fill]
    refine congrArg Real.exp (congrArg (betaChi * ·) (Finset.sum_congr rfl ?_))
    intro e h
    obtain ⟨h₁,h₂⟩ := endpoints_mem h
    unfold target at h₂
    rw [hf η _ (.inr h₁),hf η _ (.inr h₂)]
  simp only [refresh,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill A _).measurable.aemeasurable hx.1.aestronglyMeasurable,
    integral_patternLaw,finiteExpectation,hX,hW]

theorem refresh_contract (A : Finset Site) (hx : Valid X) (hy : Valid Y) :
    loss vacuum (refresh A X) (refresh A Y) ≤ loss vacuum X Y := by
  have h₁ := ((refresh_valid A hx).gap (refresh_valid A hy)).int vacuum
  have h₂ := (hx.gap hy).int vacuum
  have hg := XY.freeState_gibbs betaChi
  unfold loss
  rw [integral_update_of_gibbs hg A h₂]
  refine integral_mono h₁ (integrable_update_of_gibbs hg A h₂) fun σ => ?_
  have hu := abs_integral_le_integral_abs (μ := (updateLaw betaChi A σ).toMeasure)
    (f := fun τ => X τ - Y τ)
  rw [integral_sub (hx.int _) (hy.int _)] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
