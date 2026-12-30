module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Regroup
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Thicken each ancestor set by twice the required guard. Its parent contracts the added width, and all ancestors fit in a single local box after logarithmically many levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {m g K n : ℕ} {i j : Site} {W : Finset Site}

private theorem double_le (hm : 1 ≤ m) (g : ℕ) : 2*g ≤ g * width m := by
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (by unfold width; omega)

private theorem across {k : Site} {r s : ℕ} (hj : j ∈ window r i) (hk : k ∈ window s j) :
    k ∈ window (s+r) i := by
  rw [window,Block.mem_move_box] at hj hk ⊢
  rw [Nat.cast_add,← sub_add_sub_cancel k j i]
  exact (norm_add_le ..).trans (add_le_add hk hj)

private theorem shrink (hm : 1 ≤ m) (h : j ∈ window (2*g) i) :
    Block.index 0 m j ∈ window g (Block.index 0 m i) := by
  have hi : i ∈ window m (Block.center 0 m (Block.index 0 m i)) := Block.index_mem 0 m i
  apply Block.mem_ball.mp
  exact Finset.map_subset_map.mpr (Critical.Cut.box_subset
    (Nat.add_le_add_right (double_le hm g) m)) (across hi h)

private theorem compact (hm : 1 ≤ m) (hi : i ∈ box (2^K)) :
    (Block.index 0 m)^[K] i ∈ box 1 := by
  induction K generalizing i with
  | zero => simpa using hi
  | succ K ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    refine Recovery.Layer.Band.Tree.index_iff.mpr (Critical.Cut.box_subset ?_ hi)
    rw [pow_succ',combine]
    exact (double_le hm _).trans (Nat.le_add_right _ _)

/-- A family of finite record sets at all levels, starting at the desired sites. -/
def ancestors (m g : ℕ) (W : Finset Site) (j : ℕ) : Finset Site :=
  W.biUnion fun i => window (2*g) ((Block.index 0 m)^[j] i)

theorem ancestors_zero (m g : ℕ) (W : Finset Site) : W ⊆ ancestors m g W 0 :=
  fun i hi => mem_biUnion.mpr ⟨i,hi,window_self _ _⟩

theorem ancestors_top (hm : 1 ≤ m) (hW : W ⊆ box (2^K)) (hn : 2*g+1 ≤ n) :
    ancestors m g W K ⊆ box n := by
  intro i hi
  obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
  have ha : (Block.index 0 m)^[K] j ∈ window 1 0 :=
    window_iff.mpr (by simpa using compact hm (hW hj))
  exact Critical.Cut.box_subset hn (by simpa using window_iff.mp (across ha hi))

theorem ancestors_card (m g : ℕ) (W : Finset Site) (j : ℕ) :
    (ancestors m g W j).card ≤ W.card*(2*(2*g)+1)^3 := by
  unfold ancestors
  refine card_biUnion_le_card_mul _ _ _ fun _ _ => ?_
  rw [window,StatisticalMechanics.move,card_map,box_card]

theorem ancestors_buffered (hm : 1 ≤ m) (g : ℕ) (W : Finset Site) (j : ℕ) :
    Buffered ((ancestors m g W j).image (Block.index 0 m)) (ancestors m g W (j+1)) g := by
  intro i hi v hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,hk⟩ := mem_biUnion.mp hk
  refine mem_biUnion.mpr ⟨x,hx,?_⟩
  rw [Function.iterate_succ_apply',two_mul]
  exact across (shrink hm hk) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
