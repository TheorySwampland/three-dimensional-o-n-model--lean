module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Law

/-! Finite-quotient translations act simultaneously on sites carrying
marks and on spins. The conditional spin law transforms with the marks,
so the joint expectation is translation invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T]

def markShift (t : T) (ω : T → Option (Fin 3)) : T → Option (Fin 3) := fun a => ω (t+a)

def markShiftEquiv (t : T) : Equiv.Perm (T → Option (Fin 3)) :=
  Equiv.arrowCongr (Equiv.addLeft t).symm (Equiv.refl _)

theorem markShiftEquiv_apply (t : T) (ω : T → Option (Fin 3)) :
    markShiftEquiv t ω = markShift t ω := rfl

variable [Fintype T]

theorem mass_markShift (s : ℝ) (c : Fin 3 → ℝ) (t : T) (ω : T → Option (Fin 3)) :
    mass s c (markShift t ω) = mass s c ω :=
  Equiv.prod_comp (Equiv.addLeft t) (fun a => chance s c (ω a))

variable (P : Perturbation N)

theorem score_shift (s x : ℝ) (t : T) (ω : T → Option (Fin 3)) (η : PeriodicConfig N T) :
    P.score s x (markShift t ω) (torusShift t η) = P.score s x ω η :=
  Equiv.sum_comp (Equiv.addLeft t) (fun a => s * P.linear x (η a) + P.mark (ω a) (η a))

theorem law_shift (β : ℝ) (π : Site →+ T) (s x : ℝ) (t : T) (ω : T → Option (Fin 3)) :
    (P.law β π s x ω).map (torusShift t) = P.law β π s x (markShift t ω) := by
  have ht := stationary_torusLaw N β π
  have hc := (P.continuous_score s x (markShift t ω)).rexp
  have hz := ht.integral_shift t hc
  simp only [score_shift] at hz
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_torusShift N t).aemeasurable F.continuous.aestronglyMeasurable,
    law_toMeasure, law_toMeasure, integral_tilted, integral_tilted, hz]
  let Z := ∫ η, Real.exp (P.score s x (markShift t ω) η) ∂(torusLaw N β π).toMeasure
  simpa only [score_shift, smul_eq_mul] using ht.integral_shift t
    (F := fun η => Real.exp (P.score s x (markShift t ω) η) / Z * F η)
    ((hc.div_const Z).mul F.continuous)

theorem joint_shift (β : ℝ) (π : Site →+ T) (s x : ℝ) (t : T)
    (f : (T → Option (Fin 3)) → (T → Spin N) → ℝ) (hf : ∀ ω, Continuous (f ω)) :
    (∑ ω, mass s P.c ω * ∫ η, f (markShift t ω) (torusShift t η)
      ∂(P.law β π s x ω).toMeasure) =
    ∑ ω, mass s P.c ω * ∫ η, f ω η ∂(P.law β π s x ω).toMeasure := by
  refine Eq.trans ?_ (Equiv.sum_comp (markShiftEquiv t)
    (fun ω => mass s P.c ω * ∫ η, f ω η ∂(P.law β π s x ω).toMeasure))
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [markShiftEquiv_apply, mass_markShift, ← law_shift, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_torusShift N t).aemeasurable (hf _).aestronglyMeasurable]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
