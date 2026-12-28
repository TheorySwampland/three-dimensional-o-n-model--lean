module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Gate

/-! # Refreshing one independent height field under a Palm law

The root selection uses only the locations. Resampling a height layer
keeps the positions, the priorities and the common rotation fixed, even
when it is the layer on which the root was selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

section

variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f : A × B → A}

private theorem extend_right (ρ : Measure C) [SFinite ρ]
    (h : MeasurePreserving f (μ.prod ν) μ) :
    MeasurePreserving (fun p : (C × A) × B => (p.1.1,f (p.1.2,p.2)))
      ((ρ.prod μ).prod ν) (ρ.prod μ) :=
  ((MeasurePreserving.id ρ).prod h).comp (measurePreserving_prodAssoc ρ μ ν)

private theorem extend_left (ρ : Measure C) [SFinite ρ]
    (h : MeasurePreserving f (μ.prod ν) μ) :
    MeasurePreserving (fun p : (A × C) × B => (f (p.1.1,p.2),p.1.2))
      ((μ.prod ρ).prod ν) (μ.prod ρ) := by
  have hs : MeasurePreserving Prod.swap (μ.prod ρ) (ρ.prod μ) := Measure.measurePreserving_swap
  have ht : MeasurePreserving Prod.swap (ρ.prod μ) (μ.prod ρ) := Measure.measurePreserving_swap
  exact ht.comp ((extend_right ρ h).comp (hs.prod (MeasurePreserving.id ν)))

end

def replaceSide (p : Height.Ordered) (η : Height.Label) : Height.Ordered :=
  ((p.1.1,η),p.2)

def replaceHeight (a : Bool) (ω : Sample) (η : Height.Label) : Sample :=
  if a then (ω.1,ω.2.1,replaceSide ω.2.2 η) else (ω.1,replaceSide ω.2.1 η,ω.2.2)

theorem preserving_replaceSide :
    MeasurePreserving (Function.uncurry replaceSide)
      (Height.orderedLaw.toMeasure.prod Height.law.toMeasure) Height.orderedLaw.toMeasure := by
  have : SFinite Height.uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite Height.law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have hs : MeasurePreserving Prod.snd (Height.law.toMeasure.prod Height.law.toMeasure)
      Height.law.toMeasure := measurePreserving_snd
  exact extend_left Height.uniform (extend_right offsetLaw.toMeasure hs)

theorem replaceHeight_law (a : Bool) :
    MeasurePreserving (Function.uncurry (replaceHeight a))
      (law.toMeasure.prod Height.law.toMeasure) law.toMeasure := by
  let μ := (uniformGroup 3).toMeasure
  let ρ := Height.orderedLaw.toMeasure
  have : SFinite ρ := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite Height.law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  cases a
  · exact extend_right μ (extend_left ρ preserving_replaceSide)
  · exact extend_right μ (extend_right ρ preserving_replaceSide)

theorem priority_replaceHeight (a : Bool) (ω : Sample) (η : Height.Label) (i : Label) :
    priority (replaceHeight a ω η) i = priority ω i := by
  rcases i with ⟨b,i⟩
  cases a <;> cases b <;> rfl

variable (N : Nets)

theorem point_replaceHeight (a : Bool) (ω : Sample) (η : Height.Label) (i : Label) :
    N.point (replaceHeight a ω η) i = N.point ω i := by
  rcases i with ⟨b,i⟩
  cases a <;> cases b <;> rfl

theorem height_replaceHeight (a : Bool) (ω : Sample) (η : Height.Label) (i : Label) :
    N.height (replaceHeight a ω η) i =
      if i.1 = a then Height.level N.k N.D η i.2 else N.height ω i := by
  rcases i with ⟨b,i⟩
  cases a <;> cases b <;> rfl

private theorem finite_probability {X : Type} [MeasurableSpace X] (ρ : ProbabilityMeasure X) :
    SFinite ρ.toMeasure := inferInstance

theorem preserving_replaceHeight (b a : Bool) :
    MeasurePreserving (Function.uncurry (replaceHeight a))
      ((N.palmLaw b).toMeasure.prod Height.law.toMeasure) (N.palmLaw b).toMeasure := by
  have : SFinite Height.law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite law.toMeasure := finite_probability law
  have he : Function.uncurry (replaceHeight a) ⁻¹' N.gate b = N.gate b ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_preimage,gate,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,and_true,
      anchor,N.point_replaceHeight,Function.uncurry]
  have h := (replaceHeight_law a).restrict_preimage (N.measurable_gate b)
  rw [he,← Measure.restrict_prod_eq_prod_univ] at h
  change MeasurePreserving _
    (((ENNReal.ofReal (N.intensity b))⁻¹ • law.toMeasure.restrict (N.gate b)).prod
      Height.law.toMeasure) _
  rw [Measure.prod_smul_left]
  exact h.smul_measure _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
