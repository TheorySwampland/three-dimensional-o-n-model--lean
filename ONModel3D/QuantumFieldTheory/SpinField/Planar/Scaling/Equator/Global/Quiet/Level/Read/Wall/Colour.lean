module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Batch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read one colour at a time. The pin set for a cell depends on
the preceding colours. It remains sparse because all new spins belong
to the original wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory StatisticalMechanics Prior.Volume Prior.Sheet
open Plane (sample)

variable {I : Type} [Fintype I] {m n : ℕ} {J P : Finset Site}
    {t : I → Tile m} {p : I → ℕ} {B Q : ℝ}

structure Colour (J P : Finset Site) (t : I → Tile m) (p : I → ℕ) (n : ℕ) : Prop where
  below : ∀ i, p i < n
  free : ∀ i, Disjoint J (t i).part
  away : ∀ i, Disjoint P (t i).small
  parts : Pairwise fun i j => Disjoint (t i).part (t j).part
  separate : ∀ i j, i ≠ j → p i = p j → Disjoint (t i).small (t j).small

namespace Colour

def prior (p : I → ℕ) (j : ℕ) := univ.filter fun i => p i < j
def row (p : I → ℕ) (j : ℕ) := univ.filter fun i => p i = j
def record (J : Finset Site) (t : I → Tile m) (p : I → ℕ) (j : ℕ) :=
  J ∪ pieces t (prior p j)
def cost (J : Finset Site) (t : I → Tile m) (p : I → ℕ) (i : I) (x : Config) :=
  (t i).score (record J t p (p i)) (shift (t i).centre x)

theorem omit_part (h : Colour J P t p n) (i : I) : Disjoint (record J t p (p i)) (t i).part := by
  refine disjoint_union_left.mpr ⟨h.free i,(disjoint_biUnion_left ..).mpr fun j hj => ?_⟩
  exact h.parts (fun e => (mem_filter.mp hj).2.ne (congrArg p e))

theorem batch (h : Colour J P t p n) (j : ℕ) : Batch (record J t p j) P t (row p j) := by
  refine ⟨fun i hi => ?_,fun i _ => h.away i,?_⟩
  · rw [← (mem_filter.mp hi).2]
    exact h.omit_part i
  intro i hi k hk hik
  exact h.separate i k hik ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)

theorem row_cost (h : Colour J P t p n) (hj : J ⊆ box m) (hp : P ⊆ box m) (j : ℕ) :
    Expense (sample m).toMeasure (fun x =>
      gain m (record J t p j) P (pieces t (row p j)) x - ∑ i ∈ row p j, cost J t p i x) 2 := by
  have he (x : Config) : ∑ i ∈ row p j, cost J t p i x =
      ∑ i ∈ row p j, (t i).score (record J t p j) (shift (t i).centre x) := by
    refine sum_congr rfl fun i hi => ?_
    rw [cost,(mem_filter.mp hi).2]
  simp_rw [he]
  exact (h.batch j).price (union_subset hj (pieces_inside ..)) hp

theorem accumulated (h : Colour J P t p n) (hj : J ⊆ box m) (hp : P ⊆ box m) (j : ℕ) :
    Expense (sample m).toMeasure (fun x =>
      gain m J P (pieces t (prior p j)) x - ∑ i ∈ prior p j, cost J t p i x) (1 + 2*j) := by
  classical
  induction j with
  | zero =>
    have he (x : Config) : gain m J P ∅ x = 0 := by simp only [gain,union_empty]; ring
    simpa [prior,pieces,he] using Expense.zero (μ := (sample m).toMeasure)
  | succ j ih =>
    have he : prior p (j+1) = prior p j ∪ row p j := by
      ext i
      simp only [prior,row,mem_filter,mem_union,mem_univ,true_and]
      omega
    have hd : Disjoint (prior p j) (row p j) :=
      disjoint_left.mpr fun i hi hi' => (mem_filter.mp hi).2.ne (mem_filter.mp hi').2
    have hh := ih.add (h.row_cost hj hp j)
    rw [he,Nat.cast_succ,show 1 + 2*((j:ℝ)+1) = 1 + 2*j + 2 by ring]
    have hu : pieces t (prior p j ∪ row p j) = pieces t (prior p j) ∪ pieces t (row p j) :=
      union_biUnion
    simp_rw [hu,gain_add,sum_union hd,add_sub_add_comm]
    exact hh

theorem pins (hs : Sparse (J ∪ pieces t univ) Q) (j : ℕ) : Sparse (record J t p j) Q :=
  hs.restrict (union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _
    (subset_univ _)))

def cells (h : Colour J P t p n) (hb : Coefficient Q B)
    (hs : Sparse (J ∪ pieces t univ) Q) (i : I) : Cell m B :=
  (t i).cell hb (pins hs (p i)) (h.omit_part i)

theorem charge (h : Colour J P t p n) (hj : J ⊆ box m) (hp : P ⊆ box m)
    (hb : Coefficient Q B) (hs : Sparse (J ∪ pieces t univ) Q) :
    Expense (sample m).toMeasure (fun x => gain m J P (pieces t univ) x -
      ∑ i, (h.cells hb hs i).read x) (1 + 2*n) := by
  have hh := h.accumulated hj hp n
  rw [show prior p n = univ from filter_true_of_mem (fun i _ => h.below i)] at hh
  refine hh.mono (continuous_gain.sub (continuous_finsetSum _ fun i _ =>
    (h.cells hb hs i).continuous)) fun x => sub_le_sub_left ?_ _
  exact sum_le_sum fun i _ => (t i).cell_le hb (pins hs (p i)) (h.omit_part i) x

end Colour

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
