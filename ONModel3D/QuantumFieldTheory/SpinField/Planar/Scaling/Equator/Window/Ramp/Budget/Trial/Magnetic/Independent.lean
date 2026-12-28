module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Basic

/-! # Fresh reference draws for the mixed experiment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

def replace (j : Tag) (p : Sample × Relay.Bit) : Sample :=
  (p.1.1, Function.update p.1.2 j p.2)

theorem bits_fresh (μ : Measure White.Sample) [IsProbabilityMeasure μ] (j : Tag) :
    MeasurePreserving (replace j) ((μ.prod bits).prod fair) (μ.prod bits) :=
  ((MeasurePreserving.id μ).prod (White.refresh fair j)).comp
    (measurePreserving_prodAssoc μ bits fair)

def bitReset (j : Tag) : Reset same base (.inr j) Relay.Bit where
  ρ := ⟨fair, inferInstance⟩
  put := replace j
  fresh := bits_fresh White.base j
  fixed := by
    rintro x z ((i|i)|k) hk
    · rfl
    · rfl
    · exact Function.update_of_ne (fun e => hk (congrArg Sum.inr e)) _ _
  matchAt := by
    rintro x y z (i|k) h
    · exact h.resolve_left (by simp)
    · by_cases he : k = j
      · subst k
        simp [replace, same]
      · simp only [replace, same, Function.update_of_ne he]
        exact h.resolve_left (fun e => he (Sum.inr.inj e))

def oldReset {Ω : Type} [MeasurableSpace Ω] {i : Label}
    (w : Reset White.same White.base i Ω) : Reset same base (.inl i) Ω where
  ρ := w.ρ
  put p := (w.put (p.1.1,p.2), p.1.2)
  fresh := (w.fresh.prod (MeasurePreserving.id bits)).comp
    (((measurePreserving_prodAssoc White.base w.ρ.toMeasure bits).symm _).comp
      (((MeasurePreserving.id White.base).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc White.base bits w.ρ.toMeasure)))
  fixed := by
    rintro x z (j|j) hj
    · exact w.fixed x.1 z j (fun e => hj (congrArg Sum.inl e))
    · rfl
  matchAt := by
    rintro x y z (j|j) h
    · exact w.matchAt x.1 y.1 z j (h.imp_left Sum.inl.inj)
    · exact h.resolve_left (by simp)

theorem independent : Dual.Independent same base := by
  rintro (i|j)
  · obtain ⟨Ω,inst,⟨w⟩⟩ := White.independent i
    exact ⟨Ω,inst,⟨oldReset w⟩⟩
  · exact ⟨_,_,⟨bitReset j⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
