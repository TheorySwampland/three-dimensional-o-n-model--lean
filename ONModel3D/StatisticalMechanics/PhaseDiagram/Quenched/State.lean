module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Blend
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Shift

/-! The spin marginal of the marked system on a quotient and its
periodic extension. Averaging with the independent mark probabilities
restores translation invariance already at finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  (P : Perturbation N) (β : ℝ) (π : Site →+ T) {s : ℝ} (hs : Valid s P.c) (x : ℝ)

def mixture : ProbabilityMeasure (PeriodicConfig N T) :=
  blend hs (P.law β π s x)

def state : ProbabilityMeasure (SpinConfiguration N) :=
  periodLaw π (P.mixture β π hs x)

theorem integral_mixture {F : PeriodicConfig N T → ℝ} (hf : Continuous F) :
    (∫ η, F η ∂(P.mixture β π hs x).toMeasure) =
      ∑ ω, mass s P.c ω * ∫ η, F η ∂(P.law β π s x ω).toMeasure :=
  integral_blend hs (P.law β π s x) hf

theorem integral_state {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(P.state β π hs x).toMeasure) =
      ∑ ω, mass s P.c ω * ∫ η, F (extendPeriod π η) ∂(P.law β π s x ω).toMeasure := by
  rw [state, integral_periodLaw π _ hf]
  exact P.integral_mixture β π hs x (hf.comp (continuous_extendPeriod N π))

theorem stationary_mixture : StationaryPeriod (P.mixture β π hs x) := by
  intro t
  refine ⟨(continuous_torusShift N t).measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_torusShift N t).aemeasurable F.continuous.aestronglyMeasurable,
    P.integral_mixture β π hs x (F := fun η => F (torusShift t η))
      (F.continuous.comp (continuous_torusShift N t)), P.integral_mixture β π hs x F.continuous]
  exact P.joint_shift β π s x t (fun _ => F) (fun _ => F.continuous)

theorem mixture_shift (t : T) :
    (P.mixture β π hs x).map (torusShift t) = P.mixture β π hs x :=
  ProbabilityMeasure.toMeasure_injective (P.stationary_mixture β π hs x t).map_eq

theorem stationary_state : IsTranslationInvariant (P.state β π hs x) :=
  stationary_periodLaw π (P.stationary_mixture β π hs x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
