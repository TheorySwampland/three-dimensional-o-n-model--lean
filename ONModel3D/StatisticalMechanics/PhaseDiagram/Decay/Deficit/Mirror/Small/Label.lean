module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Moment

/-! Selecting one or two labels and extracting the connected coefficient from their moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

def noneOf (n : ℕ) : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
def oneOf (e : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ => e, fun _ _ _ => Subsingleton.elim _ _⟩
def twoOf {e e' : Fin n} (h : e ≠ e') : Fin 2 ↪ Fin n :=
  ⟨![e,e'], fun i j => by fin_cases i <;> fin_cases j <;> simp [h, Ne.symm h]⟩

theorem labels_eq {u v : ℕ} (a : Fin u ↪ Fin f) (d : Fin v ↪ Fin n) :
    univ.map (labels a d) = (univ.map a).map .inl ∪ (univ.map d).map .inr := by
  ext l
  constructor
  · intro h
    obtain ⟨e | e,_,rfl⟩ := mem_map.1 h
    · exact mem_union_left _ (mem_map_of_mem _ (mem_map_of_mem a (mem_univ e)))
    · exact mem_union_right _ (mem_map_of_mem _ (mem_map_of_mem d (mem_univ e)))
  · intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨_,h₁,rfl⟩ := mem_map.1 h
      obtain ⟨e,_,rfl⟩ := mem_map.1 h₁
      exact mem_map.2 ⟨.inl e,mem_univ _,rfl⟩
    · obtain ⟨_,h₁,rfl⟩ := mem_map.1 h
      obtain ⟨e,_,rfl⟩ := mem_map.1 h₁
      exact mem_map.2 ⟨.inr e,mem_univ _,rfl⟩

theorem map_none (n : ℕ) : univ.map (noneOf n) = ∅ := by simp

theorem map_one (e : Fin n) : univ.map (oneOf e) = {e} := by
  rw [show (univ : Finset (Fin 1)) = {0} by decide, map_singleton]
  rfl

theorem map_two {e e' : Fin n} (h : e ≠ e') : univ.map (twoOf h) = {e,e'} := by
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide, map_insert, map_singleton]
  rfl

theorem expo_single {I : Type} [DecidableEq I] (F : Series I ℝ) (a : I) :
    expo F {a} = F {a} := by
  rw [← insert_empty_eq, expo_insert _ (notMem_empty _), Series.mul_empty, expo_empty,
    mul_one, Series.slot_apply _ (notMem_empty _)]

theorem expo_pair {I : Type} [DecidableEq I] (F : Series I ℝ) {a b : I} (h : a ≠ b) :
    expo F {a,b} = F {a,b} + F {a} * F {b} := by
  have ha : a ∉ ({b} : Finset I) := by simp [h]
  rw [expo_insert _ ha, ← insert_empty_eq, Series.mul_insert _ _ (notMem_empty _), Series.add_apply,
    Series.mul_empty, Series.mul_empty, Series.slot_apply _ (notMem_empty _), insert_empty_eq,
    Series.slot_apply _ ha, Series.slot_apply _ (notMem_empty _),
    Series.slot_apply _ (notMem_empty _), insert_empty_eq, insert_empty_eq, expo_single, expo_empty, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
