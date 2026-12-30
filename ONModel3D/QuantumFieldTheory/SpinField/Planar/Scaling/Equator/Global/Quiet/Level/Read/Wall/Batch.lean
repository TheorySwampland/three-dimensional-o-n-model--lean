module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read one colour of mutually separated tiles. The comparison
of the true prediction with all its local replacements uses just two
likelihood corrections, irrespective of the number of tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory Prior.Volume Prior.Sheet
open Plane (sample)

variable {m : ℕ} {I : Type} {s a : Finset I} {t : I → Tile m}
    {J P U V : Finset Site}

def pieces (t : I → Tile m) (s : Finset I) := s.biUnion fun i => (t i).part
def borders (t : I → Tile m) (s : Finset I) := s.biUnion fun i => (t i).edge

theorem pieces_inside (t : I → Tile m) (s : Finset I) : pieces t s ⊆ box m :=
  biUnion_subset.mpr fun i _ => (t i).part_small.trans (t i).small_inside

theorem borders_inside (t : I → Tile m) (s : Finset I) : borders t s ⊆ box m :=
  biUnion_subset.mpr fun i _ => (t i).edge_small.trans (t i).small_inside

theorem kernel_add (m : ℕ) (J U V : Finset Site) (x : Config) :
    kernel m J (U ∪ V) x = kernel m J U x + kernel m (J ∪ U) V x := by
  simp only [kernel,union_assoc]
  ring

theorem gain_add (m : ℕ) (J P U V : Finset Site) (x : Config) :
    gain m J P (U ∪ V) x = gain m J P U x + gain m (J ∪ U) P V x := by
  simp only [gain,union_right_comm J U P,← union_assoc]
  ring

theorem gain_kernel (m : ℕ) (J P U : Finset Site) (x : Config) :
    gain m J P U x = kernel m (J ∪ P) U x - kernel m J U x := by
  simp only [gain,kernel]
  ring

structure Batch (J P : Finset Site) (t : I → Tile m) (s : Finset I) : Prop where
  free : ∀ i ∈ s, Disjoint J (t i).part
  away : ∀ i ∈ s, Disjoint P (t i).small
  separate : (s : Set I).PairwiseDisjoint (fun i => (t i).small)

namespace Batch

theorem disjoint (h : Batch J P t s) : Disjoint (pieces t s) (borders t s) := by
  refine (disjoint_biUnion_left ..).mpr fun i hi =>
    (disjoint_biUnion_right ..).mpr fun j hj => ?_
  by_cases he : i = j
  · subst j
    exact sdiff_disjoint.symm.mono_left (t i).part_middle
  exact (h.separate hi hj he).mono (t i).part_small (t j).edge_small

private theorem known (h : Batch J P t s) (ha : a ⊆ s) {i : I} (hi : i ∈ s) (hn : i ∉ a) :
    (J ∪ P ∪ borders t s ∪ pieces t a) ∩ (t i).small =
      J ∩ (t i).small ∪ (t i).edge := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    rcases mem_union.mp hz with hz|hz
    · rcases mem_union.mp hz with hz|hz
      · have hj := (mem_union.mp hz).resolve_right fun hp => disjoint_left.mp (h.away i hi) hp hz'
        exact mem_union_left _ (mem_inter.mpr ⟨hj,hz'⟩)
      obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
      by_cases he : j = i
      · subst j
        exact mem_union_right _ hz
      exact (disjoint_left.mp (h.separate hj hi he) ((t j).edge_small hz) hz').elim
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    have he : j ≠ i := fun he => hn (he ▸ hj)
    exact (disjoint_left.mp (h.separate (ha hj) hi he) ((t j).part_small hz) hz').elim
  intro hz
  rcases mem_union.mp hz with hz|hz
  · exact mem_inter.mpr ⟨mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_inter.mp hz).1)),(mem_inter.mp hz).2⟩
  exact mem_inter.mpr ⟨mem_union_left _ (mem_union_right _
    (mem_biUnion.mpr ⟨i,hi,hz⟩)),(t i).edge_small hz⟩

private theorem compute (h : Batch J P t s) (x : Config) (ha : a ⊆ s) :
    kernel m (J ∪ P ∪ borders t s) (pieces t a) x =
      ∑ i ∈ a, ((t i).forecast J x + (t i).score J (StatisticalMechanics.shift (t i).centre x)) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [pieces,kernel]
  | insert i a hi ih =>
    have hs := (insert_subset_iff.mp ha).2
    have he : pieces t (insert i a) = pieces t a ∪ (t i).part := by
      rw [pieces,biUnion_insert,union_comm]
      rfl
    rw [he,kernel_add,ih hs,(t i).exact_score (h.known hs (ha (mem_insert_self ..)) hi),
      sum_insert hi,add_comm]

theorem price (h : Batch J P t s) (hj : J ⊆ box m) (hp : P ⊆ box m) :
    Expense (sample m).toMeasure (fun x => gain m J P (pieces t s) x -
      ∑ i ∈ s, (t i).score J (StatisticalMechanics.shift (t i).centre x)) 2 := by
  have hd : (s : Set I).PairwiseDisjoint (fun i => (t i).part) := by
    intro i hi j hj hij
    exact (h.separate hi hj hij).mono (t i).part_small (t j).part_small
  have h₁ := (Predicts.combine s hd h.free fun i hi => (t i).predicts (h.free i hi)).compare
    (union_subset hj (pieces_inside t s))
  have h₂ := negative (union_subset hj hp) (borders_inside t s) (pieces_inside t s) h.disjoint.symm
  have hh := h₁.add h₂
  rw [one_add_one_eq_two] at hh
  refine hh.mono (continuous_gain.sub (continuous_finsetSum _ fun i _ =>
    continuous_gain.comp (StatisticalMechanics.continuous_shift _))) fun x => ?_
  have he := h.compute x (Subset.refl _)
  rw [sum_add_distrib] at he
  rw [gain_kernel,gain_kernel]
  dsimp only [pieces] at he ⊢
  linarith only [he]

end Batch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
