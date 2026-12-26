module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Restrict

/-! The moment at a specified subset of labels equals its own unrestricted experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
variable {u v : ℕ}

/-- The inverse to restricting an assignment is to extend by zero off the selected labels. -/
theorem sample_restrict {I J V : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Zero V]
    (e : I ↪ J) (U : J → Finset V) (F : (J → V) → ℝ) (G : (I → V) → ℝ)
    (h : ∀ z, F z = G (z ∘ e)) :
    ∑ z ∈ sample U (univ.map e), F z = ∑ y ∈ Fintype.piFinset (U ∘ e), G y := by
  refine sum_nbij' (fun z => z ∘ e) (fun y => Function.extend e y 0)
    (fun z hz => Fintype.mem_piFinset.2 fun i =>
      (mem_sample.1 hz).1 _ (mem_map_of_mem _ (mem_univ i))) ?_ ?_ ?_ (fun z _ => h z)
  · intro y hy
    rw [mem_sample]
    constructor
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_map.1 hj
      rw [e.injective.extend_apply]
      exact Fintype.mem_piFinset.1 hy i
    · intro j hj
      rw [Function.extend_apply']
      · rfl
      · exact fun ⟨i,hi⟩ => hj (mem_map.2 ⟨i,mem_univ _,hi⟩)
  · intro z hz
    funext j
    by_cases hj : j ∈ univ.map e
    · obtain ⟨i,_,rfl⟩ := mem_map.1 hj
      rw [e.injective.extend_apply]
      rfl
    · rw [Function.extend_apply', (mem_sample.1 hz).2 _ hj]
      · rfl
      · exact fun ⟨i,hi⟩ => hj (mem_map.2 ⟨i,mem_univ _,hi⟩)
  · intro y _
    exact funext (e.injective.extend_apply y 0)

theorem contribution_map (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n)
    (p : ℤ) (w : Fin n → ℕ) (U : Tag f n → Finset Mark) (H : Tag f n → Mark → ℝ) :
    expo (contribution i j ν R p w U H) (univ.map (labels a d)) =
      expo (contribution i j ν R p (w ∘ d) (U ∘ labels a d) (H ∘ labels a d)) univ := by
  rw [contribution, contribution, ← weighted_expo (connected_uses _),
    ← weighted_expo (connected_uses _), weighted, weighted, sample_univ]
  refine sample_restrict (labels a d) U _ _ fun z => ?_
  rw [prod_map, expo_map, connected, ← expo_over, lift]
  simp only [Mirror.over, mem_univ, filter_true, Function.comp_apply]

theorem moment (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (r : Fin n → Fin B) (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) :
    expo (A.block i j ν R K r) (univ.map (labels a d)) =
      ∫ σ, paired i j ν R A.p (A.V ∘ a) (A.u ∘ a) (A.c ∘ a) (A.H ∘ a) σ *
        ∏ l, layer i j ν R K A.p (A.S (r (d l))) (A.w (r (d l))) (A.E (r (d l))) A.a σ ∂ν.toMeasure := by
  rw [Layout.block, contribution_map, ← experiment_mean hs]
  have h₁ : A.domain K r ∘ labels a d = choices K (A.V ∘ a) (A.S ∘ r ∘ d) := by
    funext l
    cases l <;> rfl
  have h₂ : A.coeff r ∘ labels a d = weight (A.gram ∘ a) (A.E ∘ r ∘ d) A.a := by
    funext l
    cases l <;> rfl
  rw [h₁, h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ =>
    experiment_eq hr (fun l => h.row (a l)) (fun l => h.full (a l))
      (A.S ∘ r ∘ d) (A.w ∘ r ∘ d) (A.E ∘ r ∘ d) A.a σ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
