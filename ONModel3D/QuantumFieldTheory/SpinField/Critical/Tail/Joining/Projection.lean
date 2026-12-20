module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Pair
public import Mathlib.Probability.Kernel.Condexp

/-! Conditional means for the exterior tail in continuity/tail.md.
An exterior event is Borel and is unchanged by alterations on any
finite set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open Set
open scoped ENNReal

variable {N : ℕ+}

@[instance_reducible] def exterior (N : ℕ+) : MeasurableSpace (SpinConfiguration N) where
  MeasurableSet' E := MeasurableSet E ∧ ∀ (Λ : Finset Site) (σ τ : SpinConfiguration N),
    (∀ x ∉ Λ, σ x = τ x) → (σ ∈ E ↔ τ ∈ E)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl,fun Λ σ τ he => not_congr (h.2 Λ σ τ he)⟩
  measurableSet_iUnion _ h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun Λ σ τ he => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 Λ σ τ he

theorem exterior_le (N : ℕ+) : exterior N ≤ (inferInstance : MeasurableSpace (SpinConfiguration N)) := fun _ h => h.1

def translate (v : Site) (F : C(SpinConfiguration N,ℝ)) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => F (shift v σ),F.continuous.comp (continuous_shift _)⟩

@[simp] theorem translate_apply (v : Site) (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) :
    translate v F σ = F (shift v σ) := rfl

def P (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ)) :
    SpinConfiguration N → ℝ := μ.toMeasure[⇑F | exterior N]

theorem P_memLp (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ)) :
    MemLp (P μ F) 2 μ.toMeasure :=
  MemLp.condExp (by norm_num) (F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))

theorem P_measurable (μ : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N,ℝ)) : Measurable (P μ F) :=
  (stronglyMeasurable_condExp.measurable.mono (exterior_le N) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
