module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Coupling

import Mathlib.Probability.Independence.Basic

/-! Keep the same spin configuration and all old noise coordinates
when one sensor is inserted. This gives a concrete coupling of the two
report spaces with exactly the prescribed noise laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh.Grid ProbabilityTheory

variable {I K : Type} [Fintype I] [Fintype K]

/-- Restrict the original noise to the old labels, retaining both colors. -/
def oldNoise (e : Option K ≃ I) (ξ : I × Fin 2 → ℝ) (u : K × Fin 2) : ℝ :=
  ξ (e (some u.1), u.2)

theorem oldNoise_preserving (e : Option K ≃ I) :
    MeasurePreserving (oldNoise e) (noise I) (noise K) := by
  let g : K × Fin 2 → I × Fin 2 := fun u => (e (some u.1), u.2)
  have hg : Function.Injective g := by
    intro u v h
    exact Prod.ext (Option.some.inj (e.injective (congrArg Prod.fst h)))
      (congrArg (fun w : I × Fin 2 => w.2) h)
  have hh : iIndepFun (fun i (ξ : I × Fin 2 → ℝ) => ξ i) (noise I) :=
    iIndepFun_pi (μ := fun _ : I × Fin 2 => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have he (u : K × Fin 2) : MeasurePreserving (fun ξ : I × Fin 2 → ℝ => ξ (g u))
      (noise I) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) (g u)
  refine ⟨Measurable.of_eval fun u => (he u).measurable,
    ((hh.precomp hg).map_fun_eq_pi_map (fun u => (he u).aemeasurable)).trans ?_⟩
  exact congrArg Measure.pi (funext fun u => (he u).map_eq)

def omitReport (e : Option K ≃ I) :
    SpinConfiguration 2 × (I × Fin 2 → ℝ) → SpinConfiguration 2 × (K × Fin 2 → ℝ) :=
  Prod.map id (oldNoise e)

theorem omitReport_preserving (ν : Law) (e : Option K ≃ I) :
    MeasurePreserving (omitReport e)
      (ν.toMeasure.prod (noise I)) (ν.toMeasure.prod (noise K)) :=
  (MeasurePreserving.id ν.toMeasure).prod (oldNoise_preserving e)

variable {ν : Law} {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable} {W : K → Axis → Fin 2 → Observable}

/-- Averaged variation of the score law after erasing the new sensor. -/
def eraseDistance (ν : Law) (e : Option K ≃ I)
    (S : I × Fin 2 → Observable) (V : I → Axis → Fin 2 → Observable)
    (T : K × Fin 2 → Observable) (W : K → Axis → Fin 2 → Observable)
    (j : K) (b : Axis) : ℝ :=
  ∫ p, tvDist (scoreLaw ν S V (e (some j)) b p)
    (scoreLaw ν T W j b (omitReport e p)) ∂ν.toMeasure.prod (noise I)

theorem noiseScore_erase (e : Option K ≃ I)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a u, IsBoundedObservable (V k a u))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ k a u, IsBoundedObservable (W k a u))
    (j : K) (b : Axis) {L : ℝ} (hL : 0 < L) :
    (∫ σ, |noiseScore ν S V (e (some j)) b σ - noiseScore ν T W j b σ| ∂ν.toMeasure) ≤
      L * eraseDistance ν e S V T W j b +
        (speedSq ν V (e (some j)) b + speedSq ν W j b) / L :=
  noiseScore_gap (ρ := ⟨ν.toMeasure.prod (noise I), inferInstance⟩) hS hV hT hW
    (MeasurePreserving.id _) (omitReport_preserving ν e) (.of_forall fun _ => rfl) hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
