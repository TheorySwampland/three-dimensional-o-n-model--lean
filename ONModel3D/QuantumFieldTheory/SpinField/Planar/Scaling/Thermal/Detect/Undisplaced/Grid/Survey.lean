module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Modest

/-! The channels of a survey are controlled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Chain.Variation

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {ω : Sample} {k : Nets.Label} {S : Finset Nets.Label}

theorem controlled_survey_div (hν : Row β ν) (hc : N.Comparable)
    (hs : S ⊆ insert k (N.patch ω k)) (r : ℕ) (j : ↥S) :
    let c := motionRate N.k W
    let B := motionBudget N.k W
    let M := N.depth k.1
    (∀ i, Posterior.Controlled ν c B ((N.survey W ν r ω k S j).signal i)) ∧
    (∀ i a t, Posterior.Controlled ν c B (fun σ =>
      (N.surveyData W ν r ω k S j).drive i (Chain.probe a) t σ / M)) ∧
    (∀ i a b t, Posterior.Controlled ν c B (fun σ =>
      (N.surveyAcceleration W ν r ω k S j).change i a b t σ / M^2)) := by
  have hd := N.depth_one k.1
  have ha := (motionRate_pos W N.k).le
  have hpos := N.survey_pos W ν r hs j
  refine ⟨fun i => ?_, fun i a t => ?_, fun i a b t => ?_⟩
  · exact (((Nets.survey_regular N) W hν hc r ω k S j).signal ν (Or.inl rfl) i).weaken
      ha (min_le_left _ _) (le_max_left _ _)
  · simp only [N.survey_drive]
    exact (Chain.Variation.controlled_first_div hν N.hk (N.length_four i.val.1) (N.height_le ω i)
      (r := r) (Or.inl rfl) W ω.1 (N.relative_length hc k.1 i.val.1) hd
      (hpos i) a (N.point ω i) t).weaken ha (min_le_right _ _) (le_max_right _ _)
  · exact (Chain.Variation.controlled_second_div hν N.hk (N.length_four i.val.1) (N.height_le ω i)
      (r := r) (Or.inl rfl) W ω.1 (N.relative_length hc k.1 i.val.1) hd
      (hpos i) a b (N.point ω i) t).weaken ha (min_le_right _ _) (le_max_right _ _)

theorem controlled_survey (hν : Row β ν) (hc : N.Comparable)
    (hs : S ⊆ insert k (N.patch ω k)) (r : ℕ) (j : ↥S) :
    let c := motionRate N.k W / (N.depth k.1)^4
    let B := motionBudget N.k W * (N.depth k.1)^4
    (∀ i, Posterior.Controlled ν c B ((N.survey W ν r ω k S j).signal i)) ∧
    (∀ i a t, Posterior.Controlled ν c B
      ⇑((N.surveyData W ν r ω k S j).drive i (Chain.probe a) t)) ∧
    (∀ i a b t, Posterior.Controlled ν c B
      ⇑((N.surveyAcceleration W ν r ω k S j).change i a b t)) := by
  obtain ⟨h₀, h₁, h₂⟩ := (Nets.controlled_survey_div N) W hν hc hs r j
  have hM := N.depth_one k.1
  have ha := (motionRate_pos W N.k).le
  have hb := zero_le_one.trans (motionBudget_one W N.k)
  have hd : (N.depth k.1)^2 ≤ (N.depth k.1)^4 :=
    pow_le_pow_right₀ hM (by decide)
  refine ⟨fun i => (h₀ i).weaken (by positivity)
    (div_le_self ha (one_le_pow₀ hM)) (le_mul_of_one_le_right hb (one_le_pow₀ hM)),
    fun i a t => ?_, fun i a b t => ?_⟩
  · exact ((h₁ i a t).of_div hM hb).weaken (by positivity)
      (div_le_div_of_nonneg_left ha (by positivity) hd) (mul_le_mul_of_nonneg_left hd hb)
  · have hh := (h₂ i a b t).of_div (one_le_pow₀ hM) hb
    rw [← pow_mul] at hh
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
