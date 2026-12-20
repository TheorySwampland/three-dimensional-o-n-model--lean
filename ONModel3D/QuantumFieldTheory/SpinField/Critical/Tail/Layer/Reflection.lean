module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Input

/-! The midpoint reflection of the two replicas. Its two-layer
marginal is the exchange required in continuity/tail.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+}

def reflectSite (x : Site) : Site := fun i => if i = 0 then 1 - x 0 else x i

def reflectPair (p : Pair N) : Pair N := (p.1 ∘ reflectSite,p.2 ∘ reflectSite)

@[simp] theorem reflectSite_zero (x : Site) : reflectSite x 0 = 1 - x 0 := ite_eq_left rfl

theorem reflectSite_of_ne (x : Site) {i : Fin 3} (hi : i ≠ 0) : reflectSite x i = x i :=
  ite_eq_right hi

theorem reflectSite_involutive : Function.Involutive reflectSite := by
  intro x
  funext i
  by_cases hi : i = 0
  · subst i
    simp
  · rw [reflectSite_of_ne _ hi,reflectSite_of_ne _ hi]

theorem reflectPair_involutive (N : ℕ+) : Function.Involutive (reflectPair (N := N)) :=
  fun p => Prod.ext (funext fun x => congrArg p.1 (reflectSite_involutive x))
    (funext fun x => congrArg p.2 (reflectSite_involutive x))

theorem continuous_reflectPair (N : ℕ+) : Continuous (reflectPair (N := N)) :=
  (continuous_pi fun x => (continuous_apply (reflectSite x)).comp continuous_fst).prodMk
    (continuous_pi fun x => (continuous_apply (reflectSite x)).comp continuous_snd)

def Exchange (ρ : ProbabilityMeasure (Pair N)) : Prop :=
  ∀ (F : Pair N → ℝ), Continuous F → ∀ S : Finset Site, Local S F →
    (∀ x ∈ S, x 0 = 0 ∨ x 0 = 1) →
    (∫ p, F p ∂ρ.toMeasure) = ∫ p, F (reflectPair p) ∂ρ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
