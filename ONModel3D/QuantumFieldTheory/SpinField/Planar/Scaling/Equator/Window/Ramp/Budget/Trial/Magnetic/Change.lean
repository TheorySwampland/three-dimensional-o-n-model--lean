module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Average

/-! # Conditional information as an average over the new reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {P F E : Finset Entry}

def logChange (ν : Channel.State) (X : ℝ) (U : Finset Site) (P F E : Finset Entry) (p : Sample) :=
  Real.log (conditional ν X U (P ∪ F) E p / conditional ν X U F E p)

theorem change_measurable (ν : Channel.State) (X : ℝ) (U : Finset Site) (P F E : Finset Entry) :
    Measurable (logChange ν X U P F E) :=
  (((measurable_likelihood ..).div (measurable_likelihood ..)).div
    ((measurable_likelihood ..).div (measurable_likelihood ..))).log

theorem change_integrable (ν : Channel.State) (X : ℝ) (U : Finset Site) (P F E : Finset Entry)
    (A : Finset Tag) : Integrable (logChange ν X U P F E) (law ν X A) := by
  have he : logChange ν X U P F E = fun p =>
      Real.log (conditional ν X U (P ∪ F) E p) - Real.log (conditional ν X U F E p) :=
    funext fun p => Real.log_div (conditional_pos ..).ne' (conditional_pos ..).ne'
  rw [he]
  exact (conditional_integrable ..).sub (conditional_integrable ..)

theorem change_uses (ν : Channel.State) (X : ℝ) (hp : Inside U P) (hf : Inside U F)
    (he : Inside U E) : Uses same (P ∪ F ∪ E) (logChange ν X U P F E) := by
  intro p q h
  have h₁ : P ∪ F ⊆ P ∪ F ∪ E := subset_union_left
  have h₂ : F ∪ E ⊆ P ∪ F ∪ E := union_subset_union subset_union_right (Subset.refl _)
  have h₃ : F ⊆ P ∪ F ∪ E := subset_union_right.trans h₁
  unfold logChange conditional
  rw [uses_likelihood ν X ((hp.union hf).union he) _ _ h,
    (uses_likelihood ν X (hp.union hf)).mono h₁ _ _ h,
    (uses_likelihood ν X (hf.union he)).mono h₂ _ _ h,
    (uses_likelihood ν X hf).mono h₃ _ _ h]

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {r : Sample × Ω → Sample}

theorem average_cmi (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : Inside U P) (hf : Inside U F) (he : Inside U E) (hd : Disjoint P E)
    (hr : MeasurePreserving r (base.prod ρ) base)
    (hj : Refines (P ∪ F) (P ∪ F ∪ E) r) :
    let g := fun p => ∫ y, logChange ν X U P F E (r (p,y)) *
      (likelihood ν X U (P ∪ F ∪ E) (r (p,y)) / likelihood ν X U (P ∪ F) p) ∂ρ
    Integrable g (law ν X (P ∪ F).toRight) ∧
      cmi (H ν X) P F E = ∫ p, g p ∂law ν X (P ∪ F).toRight := by
  intro g
  obtain ⟨hi,hi'⟩ := average hν (hp.union hf) ((hp.union hf).union he) hr hj
    (change_measurable ν X U P F E) (change_uses ν X hp hf he) (change_integrable ..)
  exact ⟨hi,(cmi_log X hν hp hf he hd (Subset.refl _)).trans hi'.symm⟩

theorem refines_truth (F : Finset Entry) (Q : Finset Site) :
    Refines F (F ∪ old (truth Q)) (fill Q) := by
  intro p q h y i hi
  rcases mem_union.mp hi with hi | hi
  · rcases i with (x | j) | j
    · change fillRegion Q p.1.1 y x = fillRegion Q q.1.1 y x
      by_cases hx : x ∈ Q
      · simp [fillRegion,hx]
      simp only [fillRegion,dite_eq_right hx]
      exact h _ hi
    · exact h _ hi
    · exact h _ hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  change fillRegion Q p.1.1 y x = fillRegion Q q.1.1 y x
  simp [fillRegion,hx]

theorem refines_fresh (F : Finset Entry) (j : Tag) :
    Refines F (F ∪ fresh {j}) (replace j) := by
  intro p q h y i hi
  have hm := (bitReset j).matchAt p q y i
  rcases mem_union.mp hi with hi | hi
  · exact hm (.inr (h _ hi))
  exact hm (.inl (by simpa only [fresh,image_singleton,mem_singleton] using hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
