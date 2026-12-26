module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.End

/-! Reindexing the endpoint expansion on any subfamily of fine and coarse labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {u v : ℕ}

def labels (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) : Tag u v ↪ Tag f n :=
  a.sumMap d

def ends (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) : Endpoint u v ↪ Endpoint f n :=
  (labels a d).prodMap (.refl _)

theorem ends_map (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) :
    Box.ends (univ.map (labels a d)) = univ.map (ends a d) := by
  ext ⟨e,t⟩
  rw [Box.ends, mem_over, mem_map, mem_map]
  constructor
  · rintro ⟨l,_,rfl⟩
    exact ⟨(l,t),mem_univ _,rfl⟩
  · rintro ⟨⟨l,t'⟩,_,he⟩
    exact ⟨l,mem_univ _,congrArg Prod.fst he⟩

theorem group_eq (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) (h : Endpoint u v) :
    group (ends a d h) =
      (Function.Embedding.sumMap (.refl Bool) (d.prodMap (.refl Bool))) (group h) := by
  rcases h with ⟨l | l, t⟩ <;> rfl

theorem within_map (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) (P : Finset (Endpoint u v)) :
    Within group (P.map (ends a d)) ↔ Within group P := by
  constructor
  · intro h i hi j hj
    have he := h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj)
    rw [group_eq, group_eq] at he
    exact Function.Embedding.injective _ he
  · intro h i hi j hj
    obtain ⟨i',hi',rfl⟩ := mem_map.1 hi
    obtain ⟨j',hj',rfl⟩ := mem_map.1 hj
    rw [group_eq, group_eq, h _ hi' _ hj']

theorem part_map (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) (x : Endpoint f n → Site)
    {P : Finset (Endpoint u v)} (hP : P.Nonempty) :
    part i j ν R x (P.map (ends a d)) = part i j ν R (x ∘ ends a d) P := by
  simp only [part, cross, Series.cut, within_map]
  split
  · exact cumulant_map _ _ _ hP
  · rfl

theorem place_map (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) (p : ℤ) (w : Fin n → ℕ)
    (z : Tag f n → Mark) :
    place p w z ∘ ends a d = place p (w ∘ d) (z ∘ labels a d) := by
  funext h
  rcases h with ⟨l | l, t⟩ <;> rfl

theorem expo_map (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) (p : ℤ) (w : Fin n → ℕ)
    (z : Tag f n → Mark) :
    expo (connected i j ν R p w z) (univ.map (labels a d)) =
      expo (part i j ν R (place p (w ∘ d) (z ∘ labels a d))) univ := by
  rw [connected, ← expo_over, lift, ← place_map]
  change expo (part i j ν R (place p w z)) (Box.ends _) = _
  rw [ends_map]
  refine (congrArg (fun t : Series (Endpoint u v) ℝ => t univ) (pull_expo (ends a d) _)).trans ?_
  exact expo_congr fun _ _ hP => part_map a d _ hP

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
