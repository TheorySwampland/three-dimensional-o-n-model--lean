module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Mark

/-! Independent planar trajectories at all branches, equally described
as a product of step vectors indexed by time, each with its own drift
in each branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

theorem curry {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : I → J → Measure X) [∀ i j, IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry I J X)
      (Measure.pi fun p : I × J => μ p.1 p.2)
      (Measure.pi fun i : I => Measure.pi (μ i)) := by
  refine ⟨(MeasurableEquiv.curry I J X).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry μ
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

theorem transpose (I : Type) {J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : J → Measure X) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun W : I → J → X => fun j i => W i j)
      (Measure.pi fun _ : I => Measure.pi μ)
      (Measure.pi fun j => Measure.pi fun _ : I => μ j) := by
  have hp := measurePreserving_arrowCongr' (fun p : I × J => μ p.2) (fun p : J × I => μ p.1)
    (Equiv.prodComm I J) (MeasurableEquiv.refl X) (fun p => MeasurePreserving.id (μ p.2))
  exact (curry (fun j (_ : I) => μ j)).comp (hp.comp ((curry (fun _ : I => μ)).symm _))

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E) (u : E → ℝ) (r : Base N V E)

abbrev history (m : ℕ) (Δ : ℝ) :=
  Measure.pi fun i : Branch E => Polar.law m Δ (G.drift r i)

abbrev scene (s : ℝ) := Measure.pi fun i : Branch E => law s (G.drift r i)

abbrev steps (s : ℝ) := Measure.pi fun i : Branch E => increment s (G.drift r i)

def accumulate (W : Fin m → Branch E → ℂ) (i : Branch E) :=
  Polar.accum (fun j => W j i)

def atTime (j : Fin m) (z : Branch E → Fin m → ℂ) := fun i => z i j

def final (z : Branch E → Fin m → ℂ) := fun i => Polar.last (z i)

theorem accumulate_preserving (m : ℕ) (Δ : ℝ) :
    MeasurePreserving accumulate (Measure.pi fun _ : Fin m => steps G r Δ)
      (history G r m Δ) :=
  (measurePreserving_pi _ _ (fun i => Polar.steps_preserving m Δ (G.drift r i))).comp
    (transpose (Fin m) (fun i => increment Δ (G.drift r i)))

theorem atTime_preserving (hΔ : 0 < Δ) (j : Fin m) :
    MeasurePreserving (atTime j) (history G r m Δ) (scene G r (Polar.time Δ j)) :=
  measurePreserving_pi _ _ fun i => Polar.evaluate hΔ (G.drift r i) j

theorem final_preserving (m : ℕ) (hΔ : 0 < Δ) :
    MeasurePreserving final (history G r m Δ) (scene G r (m * Δ)) :=
  measurePreserving_pi _ _ fun i => Polar.last_preserving m hΔ (G.drift r i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
