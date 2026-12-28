module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! Realize finite-strength stars on the angle coordinates of a free box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Lattice.Certificate (score continuous_weight)
open Lattice.Certificate renaming weight → starWeight

open StatisticalMechanics NonGaussian.Bridge
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open Lattice.Certificate (continuous_phase mean joint)
open Lattice.Certificate renaming phase → spinPhase
open Ring.Endpoint (spin)

variable {A B Λ : Finset Site} {a b : Site} {β : ℝ}

/-- The angular integral for an arbitrary finite-volume spin observable. -/
theorem free_average (hβ : 0 ≤ β) (Λ : Finset Site) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    (∫ σ, F σ ∂(XY.freeLaw β Λ).toMeasure) =
      XY.angleAverage (freeGraph hβ Λ).charge (fun _ => β) 1 (F ∘ spin Λ) := by
  rw [XY.angleAverage, Prediction.free_integral hβ Λ hF,
    ← (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding]
  simp only [Prediction.density_eq, vacuum, Graph.weaken_one,
    spin, Homeomorph.symm_apply_apply, Function.comp_def]
  rfl

theorem phase_in (z : ↥Λ → Circle) (hx : a ∈ Λ) : spinPhase (spin Λ z) a = z ⟨a, hx⟩ := by
  simp only [spinPhase, Function.comp_apply, spin, fillRegion, dite_eq_left hx]
  exact XY.point.apply_symm_apply _

theorem weight_in (hA : A ⊆ Λ) (ha : a ∈ A) (t : ℝ) (z : ↥Λ → Circle) :
    starWeight A a t (spinPhase (spin Λ z)) =
      starWeight (observedSites Λ A) ⟨a, hA ha⟩ t z := by
  apply congrArg (fun s => Real.exp (t * s))
  simp only [score, phase_in z (hA ha)]
  symm
  refine Finset.sum_bij (fun x _ => x.val)
    (fun x hx => (mem_observedSites _ _ x).mp hx)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, hA hx⟩, (mem_observedSites _ _ _).mpr hx, rfl⟩) ?_
  intro x _
  rw [phase_in z x.property]

theorem finite_mean (hβ : 0 ≤ β) (hA : A ⊆ Λ) (ha : a ∈ A) (t : ℝ) :
    mean (XY.freeLaw β Λ) A a t =
      XY.angleAverage (freeGraph hβ Λ).charge (fun _ => β) 1
        (starWeight (observedSites Λ A) ⟨a, hA ha⟩ t) := by
  rw [mean, free_average hβ Λ (F := fun σ => starWeight A a t (spinPhase σ))
    ((continuous_weight A a t).comp continuous_phase)]
  exact congrArg _ (funext (weight_in hA ha t))

theorem finite_joint (hβ : 0 ≤ β) (hA : A ⊆ Λ) (hB : B ⊆ Λ) (ha : a ∈ A) (hb : b ∈ B)
    (t : ℝ) : joint (XY.freeLaw β Λ) A B a b t =
      XY.angleAverage (freeGraph hβ Λ).charge (fun _ => β) 1
        (fun z => starWeight (observedSites Λ A) ⟨a, hA ha⟩ t z *
          starWeight (observedSites Λ B) ⟨b, hB hb⟩ t z) := by
  rw [joint, free_average hβ Λ (F := fun σ =>
    starWeight A a t (spinPhase σ) * starWeight B b t (spinPhase σ))
    (((continuous_weight A a t).comp continuous_phase).fun_mul
    ((continuous_weight B b t).comp continuous_phase))]
  refine congrArg _ (funext fun z => ?_)
  exact congrArg₂ (· * ·) (weight_in hA ha t z) (weight_in hB hb t z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star
