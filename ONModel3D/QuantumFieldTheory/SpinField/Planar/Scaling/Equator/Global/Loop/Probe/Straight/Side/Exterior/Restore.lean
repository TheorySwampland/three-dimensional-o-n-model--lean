module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum

/-! An exterior spatial record can be enlarged by every remaining fine digit inside a fixed region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy renaming Pattern → Row, weight → bitMass
open Plane (Bit block data)
open Plane.Bit (Pair value mass index)

namespace Exterior

variable {μ : ProbabilityMeasure (Bit → Bool)} {s t u : Finset Bit} {i : Bit} {d : ℝ}
open Plane.Weight (price price_nonneg)
open Plane.Tail (quota small remainder)

def Spatial (μ : ProbabilityMeasure (Bit → Bool)) : Prop :=
  ∀ (s : Finset Bit) (x : Row s) (ε : ℝ), 0 < ε →
    ∃ A : Finset Sweep.Site, ∀ t : Finset Bit, (∀ i ∈ t, i.1 ∉ A) → drift μ x t ≤ ε

variable {β : ℝ}

private theorem restore (h : ∀ i : Bit, Pair μ i (price β i.2)) (x : Row s)
    (ht : Disjoint s (u ∪ t)) (hu : Disjoint u t) :
    drift μ x (u ∪ t) ≤ drift μ x t + ∑ i ∈ u, 4*price β i.2 := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.insert_union] at ht ⊢
    rw [Finset.disjoint_insert_right] at ht
    rw [Finset.disjoint_insert_left] at hu
    have hj : i ∉ s ∪ (u ∪ t) := by simp [ht.1, hi, hu.1]
    refine (drift_insert (h i) (price_nonneg _ _) hj ht.2 x).trans ?_
    rw [Finset.sum_insert hi, add_comm (4 * _), ← add_assoc]
    exact add_le_add (ih ht.2 hu.2) le_rfl

theorem Spatial.decouples (hm : Spatial μ) (h : ∀ i : Bit, Pair μ i (price β i.2)) :
    Decouples μ := by
  intro s x ε hε
  obtain ⟨A, hA⟩ := hm s x _ (half_pos hε)
  obtain ⟨k, hk⟩ := ((small β A).eventually_lt_const (half_pos hε)).exists
  refine ⟨s ∪ block k A, Finset.subset_union_left, fun t ht => ?_⟩
  let v := t.filter fun i => i.1 ∈ A
  have hv : v ⊆ t := Finset.filter_subset _ _
  have hr : v ∪ (t \ v) = t := Finset.union_sdiff_of_subset hv
  have hf := hA (t \ v) (by
    intro i hi ha
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, ha⟩))
  let m := max k (v.sup Prod.snd + 1)
  have hv' : v ⊆ block m A \ block k A := by
    intro i hi
    have hp : i.2 < m :=
      (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi)).trans_le (le_max_right ..)
    exact Finset.mem_sdiff.mpr ⟨Plane.mem_block.mpr ⟨(Finset.mem_filter.mp hi).2, hp⟩,
      fun hx => Finset.disjoint_left.mp ht (hv hi) (Finset.mem_union_right _ hx)⟩
  have hc : (∑ i ∈ v, 4*price β i.2) ≤ quota β A k :=
    (Finset.sum_le_sum_of_subset_of_nonneg hv' (fun _ _ _ =>
      mul_nonneg (by norm_num) (price_nonneg _ _))).trans (remainder β A (le_max_left ..))
  have hd : Disjoint s (v ∪ (t \ v)) := by
    rw [hr]
    exact (ht.mono_right Finset.subset_union_left).symm
  have he := restore h x hd disjoint_sdiff_self_right
  rw [hr] at he
  exact he.trans ((add_le_add hf (hc.trans hk.le)).trans_eq (add_halves ε))

end Exterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
