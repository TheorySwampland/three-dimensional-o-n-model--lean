module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Products

/-! Telescope a finite product in the presence of an arbitrary fixed test. The bound uses only the number of changed factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

variable {I : Type} {s a : Finset I} {i : I} {f g : I → Observable}


theorem word_bounded (h : ∀ i ∈ s, IsBoundedObservable (f i)) :
    IsBoundedObservable (word s f) := by
  choose B hb using fun i hi => (h i hi).2
  refine ⟨measurable_prod s (fun i hi => (h i hi).1),∏ i ∈ s, if hi : i ∈ s then B i hi else 0,?_⟩
  intro σ
  rw [Meet.Marker.word,Finset.abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
  rw [dite_eq_left hi]
  exact hb i hi σ

theorem rest_bounded (hf : ∀ i, IsBoundedObservable (f i)) (hg : ∀ i, IsBoundedObservable (g i)) :
    IsBoundedObservable (rest s a i f g) := by
  apply word_bounded
  intro j _
  rw [mix]
  split
  · exact hf j
  exact hg j

theorem rest_local {T : Set Site}
    (hf : ∀ j ∈ s, j ≠ i → DependsOn (f j) T) (hg : ∀ j ∈ s, j ≠ i → DependsOn (g j) T) :
    DependsOn (rest s a i f g) T := by
  intro σ τ he
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  simp only [mix]
  split
  · exact hf j hj hne he
  exact hg j hj hne he

theorem telescope (μ : ProbabilityMeasure Ω) (s : Finset I) (f g : I → Observable)
    (H : Observable) (h : ∀ a ⊆ s, ∀ i ∈ s, i ∉ a →
      |(∫ σ, f i σ * (rest s a i f g σ * H σ) ∂μ.toMeasure) -
        (∫ σ, g i σ * (rest s a i f g σ * H σ) ∂μ.toMeasure)| ≤ η) :
    |(∫ σ, word s f σ * H σ ∂μ.toMeasure) -
      (∫ σ, word s g σ * H σ ∂μ.toMeasure)| ≤ s.card * η := by
  have he := Critical.Activation.telescope s
    (fun a => ∫ σ, word s (mix a f g) σ * H σ ∂μ.toMeasure)
    (fun _ => η) (fun a ha i hi hi' => by
      simp only [Meet.Marker.mixed_insert f g hi,Meet.Marker.mixed_before f g hi hi',mul_assoc]
      exact h a ha i hi hi')
  simpa only [Meet.Marker.mixed_full,Meet.Marker.mixed_empty,sum_const,nsmul_eq_mul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
