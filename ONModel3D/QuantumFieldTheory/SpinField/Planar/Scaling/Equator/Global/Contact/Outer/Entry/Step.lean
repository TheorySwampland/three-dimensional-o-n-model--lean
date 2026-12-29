module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Pair
import Mathlib.Topology.Order.LeftRightNhds

/-! Comparison of the actual two finite wave states with a record that
retains the face label and both ring labels at each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory UniqueCFT.Entropy
open Channel (Via)
open Plane (block layer)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open scoped Topology

def cost (d : ℝ) := price (d+d) (2*(d+d)) d

theorem small_cost {ε : ℝ} (hε : 0 < ε) : ∃ d : ℝ, 0 < d ∧ cost d < ε := by
  have hc : Continuous cost := by unfold cost price; fun_prop
  have hz : cost 0 < ε := by simpa [cost,price] using hε
  exact (eventually_mem_nhdsWithin.and ((hc.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto
    |>.eventually_lt_const hz)).exists

variable {I J K L M N : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] [DecidableEq M] [DecidableEq N] [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] [Nonempty I] [Nonempty J]
    {A B P Q : Finset Sweep.Site} {ν : ProbabilityMeasure Config} {d : ℝ}

theorem step (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hd' : 0 ≤ d)
    (n m : ℕ) (hD : P ∪ Q ⊆ layer n)
    (a : Head A P m → I) (b : Head B Q m → J) (p : Rim A P m → M) (q : Rim B Q m → N)
    (c : Rim A P m → K) (e : Rim B Q m → L) (g : K × L → I × J → I × J → ℝ)
    (hh : left ν.toMeasure (head A P m) (rest B P Q n m) (Label.tag a) ≤ d)
    (hi : left ν.toMeasure (head B Q m) (rest A Q P n m) (Label.tag b) ≤ d)
    (hp : left ν.toMeasure (rim A P m) (rim B Q m) p ≤ d)
    (hq : left ν.toMeasure (rim B Q m) (rim A P m) q ≤ d)
    (hg : let X := both (a ∘ head A P m) (b ∘ head B Q m)
          (∑ i, ∑ j, ∫ x, |reading (table (block m (layer n \ (A ∪ B))))
            (table (block m ((P \ A) ∪ (Q \ B)))) ν.toMeasure (X i) (X j) x -
            g (c (rim A P m x),e (rim B Q m x)) i j| ∂ν.toMeasure) < d) :
    let D := block m (layer n)
    let μ := Plane.data ν
    Via (I × M × K) (J × N × L) (cost d)
      (Mutual.finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
      (Mutual.finiteJoint μ D (Plane.block_disjoint m hd)) := by
  have hD' : block m P ∪ block m Q ⊆ block m (layer n) := by
    rw [← Plane.block_union]
    exact Plane.block_mono le_rfl hD
  rw [left_plane ν ha hb hd n m a] at hh
  rw [right_plane ν ha hb hd n m b] at hi
  refine plane_channel ν (block m (layer n)) (Plane.block_mono le_rfl ha)
    (Plane.block_mono le_rfl hb) (Plane.block_disjoint m hd) hD' a b
    (fun x => (p x,c x)) (fun y => (q y,e y)) (fun z => Matrix.of (g (z.1.2,z.2.2)))
    (mul_nonneg zero_le_two (add_nonneg hd' hd')) hd' (add_le_add hh hi)
    (ring_refined m p q c e hp hq) ?_
  dsimp only
  simp_rw [data_block ha hb hd hD]
  exact hg.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
