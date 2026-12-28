module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Trim

/-! Removing independent probe noise after passing to an ordinary
subtable. Each of the two report noises may be reflected separately,
without changing an ordinary-table reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior ProbabilityTheory
open Chain.Detector (joint)


variable {I J : Type} {ν : Grid.Law}

open scoped Classical in
/-- Reverse one marked noise coordinate, leaving all spins fixed. -/
def flip (u : I × Fin 2) (p : Sample I) : Sample I :=
  (p.1, fun v => if v = u then -p.2 v else p.2 v)

theorem flip_fst (u : I × Fin 2) (p : Sample I) : (flip u p).1 = p.1 := rfl

theorem flip_self (u : I × Fin 2) (p : Sample I) : (flip u p).2 u = -p.2 u := by
  simp [flip]

theorem flip_other (u : I × Fin 2) {v : I × Fin 2} (hv : v ≠ u) (p : Sample I) :
    (flip u p).2 v = p.2 v := by
  simp [flip, hv]

variable [Fintype I] [Fintype J]

theorem preserving_flip (ν : Grid.Law) (u : I × Fin 2) :
    MeasurePreserving (flip u) (joint ν I).toMeasure (joint ν I).toMeasure := by
  classical
  let f (v : I × Fin 2) (t : ℝ) := if v = u then -t else t
  have hf (v) : MeasurePreserving (f v) (gaussianReal 0 1) (gaussianReal 0 1) := by
    by_cases hv : v = u
    · simp only [f, hv, ↓reduceIte]
      exact ⟨measurable_id.neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    · simp only [f, hv, ↓reduceIte]
      exact MeasurePreserving.id _
  exact (MeasurePreserving.id ν.toMeasure).prod
    (measurePreserving_pi (f := f) _ _ hf)

/-- Symmetrization only requires integrability of the original product. -/
theorem reflect_average (u : I × Fin 2) {F G : Sample I → ℝ}
    (hF : Integrable F (joint ν I).toMeasure)
    (he : ∀ p, F p + F (flip u p) = 2 * G p) :
    Integrable G (joint ν I).toMeasure ∧
      (∫ p, F p ∂(joint ν I).toMeasure) = ∫ p, G p ∂(joint ν I).toMeasure := by
  have hp := preserving_flip ν u
  have hi : Integrable (fun p => F (flip u p)) (joint ν I).toMeasure :=
    hp.integrable_comp_of_integrable hF
  have hz : G = fun p => (F p + F (flip u p)) / 2 := by
    funext p
    rw [he]
    ring
  rw [hz]
  refine ⟨(hF.add hi).div_const 2, ?_⟩
  rw [integral_div, integral_add hF hi]
  have hfm := hF.aestronglyMeasurable
  rw [← hp.map_eq] at hfm
  have hh := integral_map hp.aemeasurable hfm
  rw [hp.map_eq] at hh
  rw [← hh]
  ring

omit [Fintype I] [Fintype J] in
theorem restrict_flip (e : J ↪ I ⊕ Fin 2) (j : Fin 2)
    (he : ∀ i, e i ≠ .inr j) (p : Sample (I ⊕ Fin 2)) :
    Mesh.Root.Trim.restrict e (flip (.inr j, 0) p) = Mesh.Root.Trim.restrict e p := by
  refine Prod.ext rfl ?_
  funext i
  exact flip_other _ (show (e i.1, i.2) ≠ (.inr j, (0 : Fin 2)) from
    fun h => he _ (congrArg Prod.fst h)) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
