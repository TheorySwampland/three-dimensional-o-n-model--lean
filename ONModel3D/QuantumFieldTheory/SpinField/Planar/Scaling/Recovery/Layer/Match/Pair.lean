module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin

/-! Two separated windows are updated within the same actual graph.
Disjointness of a region from the other region and its boundary is
enough to replace both tests by their respective wall predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Prediction (gap gap_le gap_symm gap_triangle surround)
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {π : ProbabilityMeasure Ω} {D T : Finset Site} {F G : Ω → ℝ}

theorem replace (h : Updates β D π) (hf : Continuous F) (hg : Continuous G)
    (ht : DependsOn G (D : Set Site)ᶜ) :
    (∫ σ, F σ * G σ ∂π.toMeasure) = ∫ σ, wall β D F σ * G σ ∂π.toMeasure := by
  have hi : Integrable (fun σ => F σ * G σ) π.toMeasure :=
    (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [h.integral hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [wall,← integral_mul_const,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
  erw [integral_map (continuous_fill D σ).measurable.aemeasurable (hf.mul hg).aestronglyMeasurable,
    integral_map (continuous_fill D σ).measurable.aemeasurable
      (hf.mul (continuous_const (y := G σ))).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y => congrArg (F (fillRegion D σ y) * ·) (ht ?_))
  intro i hi
  change i ∉ D at hi
  simp [fillRegion,hi]

theorem wall_support (β : ℝ) (hf : Continuous F) (hs : DependsOn F (D : Set Site)) :
    DependsOn (wall β D F) (neighborhood D : Set Site) := by
  intro σ τ he
  exact update_on_boundary β (fun i hi => he i (Finset.mem_sdiff.mp hi).1) hf
    (fun _ _ h => hs fun i hi => h i (subset_neighborhood D hi))

theorem replace_pair (hD : Updates β D π) (hT : Updates β T π)
    (hd : Disjoint T (neighborhood D))
    (hf : Continuous F) (hg : Continuous G)
    (hs : DependsOn F (D : Set Site)) (ht : DependsOn G (T : Set Site)) :
    (∫ σ, F σ * G σ ∂π.toMeasure) = ∫ σ, wall β D F σ * wall β T G σ ∂π.toMeasure := by
  have h₁ : DependsOn G (D : Set Site)ᶜ :=
    fun _ _ he => ht fun i hi => he i fun hu =>
      Finset.disjoint_left.mp hd hi (subset_neighborhood D hu)
  have h₂ : DependsOn (wall β D F) (T : Set Site)ᶜ :=
    fun _ _ he => wall_support β hf hs fun i hi => he i fun hu => Finset.disjoint_left.mp hd hu hi
  rw [replace hD hf hg h₁]
  simpa only [mul_comm (G _),mul_comm (wall β T G _)] using
    replace hT hg (continuous_wall β D hf) h₂

theorem separate {x y : Site} {d : ℕ} (h : 2*d+1 < gap x y) :
    Disjoint (move y (box d)) (neighborhood (move x (box d))) := by
  refine Finset.disjoint_left.mpr fun z hz hw => ?_
  have h₁ := gap_le.mpr hz
  have h₂ := gap_le.mpr (surround x d hw)
  have h₃ := gap_triangle x z y
  rw [gap_symm z y] at h₃
  omega

theorem pair {x y : Site} {d : ℕ} {a : ℝ} (h : 2*d+1 < gap x y)
    (hD : Updates β (move x (box d)) π) (hT : Updates β (move y (box d)) π)
    (hf : Continuous F) (hg : Continuous G)
    (hs : DependsOn F (move x (box d) : Set Site))
    (ht : DependsOn G (move y (box d) : Set Site))
    (h₁ : (∫ σ, wall β (move x (box d)) F σ ^ 2 ∂π.toMeasure) ≤ a)
    (h₂ : (∫ σ, wall β (move y (box d)) G σ ^ 2 ∂π.toMeasure) ≤ a) :
    |∫ σ, F σ * G σ ∂π.toMeasure| ≤ a := by
  have ha : 0 ≤ a := (integral_nonneg fun _ => sq_nonneg _).trans h₁
  rw [replace_pair hD hT (separate h) hf hg hs ht]
  exact (pair_bound (continuous_wall _ _ hf) (continuous_wall _ _ hg)
    (Real.sqrt_nonneg a) (Real.sqrt_nonneg a) (h₁.trans_eq (Real.sq_sqrt ha).symm)
    (h₂.trans_eq (Real.sq_sqrt ha).symm)).trans_eq (Real.mul_self_sqrt ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
