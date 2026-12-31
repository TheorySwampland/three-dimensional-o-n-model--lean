module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Area

/-! Every coordinate below a planar root has that root as its unique
iterated block index. The converse is unnecessary for the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

namespace Layout

def cone (L : Layout m) (n : ℕ) (z : Site) :=
  univ.filter fun j : L.Index =>
    L.level j ≤ n+1 ∧ (index 0 m)^[n+1-L.level j] (L.slot j) = z

theorem Area.closed (h : L.Area n N) (hz : z ∈ box N) : Closed (L.cone n z) := by
  intro u hu d
  have hw := (mem_filter.mp hu).2
  change u.val.1+1 ≤ n+1 ∧ (index 0 m)^[n+1-(u.val.1+1)] u.val.2 = z at hw
  rw [Nat.succ_sub_succ_eq_sub] at hw
  have ht := Nat.le_of_succ_le_succ hw.1
  have hc := h.regular ht (hw.2.symm ▸ hz :
    (index 0 m)^[n-u.val.1] u.val.2 ∈ box N)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [L.daughter_level,L.slot_daughter u hc d]
  refine ⟨ht.trans (Nat.le_succ _),?_⟩
  rw [show n+1-u.val.1 = n-u.val.1+1 by omega,Function.iterate_succ_apply,
    mem_tile.mp (child_mem _ _ _)]
  exact hw.2

theorem Area.owner (h : L.Area n N) (hz : z ∈ box N) {v : L.Index}
    (hb : Below L (.inr ⟨(n,z),h.root hz⟩) v) :
    (index 0 m)^[n+1-L.level v] (L.slot v) = z := by
  have he : Sum.inr (⟨(n,z),h.root hz⟩ : ↥L.nodes) ∈ L.cone n z :=
    mem_filter.mpr ⟨mem_univ _,le_rfl,by simp [level,slot]⟩
  exact (mem_filter.mp (hb _ (h.closed hz) he)).2.2

theorem index_child (k : ℕ) (z : Site) (d : ↥(box (extent m k))) :
    (index 0 m)^[k+1] (child (extent m k) z d) = z := by
  induction k generalizing z with
  | zero => exact mem_tile.mp (child_mem _ _ _)
  | succ k ih =>
    obtain ⟨⟨a,e⟩,rfl⟩ := (grid m (extent m k)).surjective d
    change (index 0 m)^[k+1+1] (child (combine m (extent m k)) z (grid m (extent m k) (a,e))) = z
    rw [Function.iterate_succ_apply',← child_child,ih,mem_tile.mp (child_mem _ _ _)]

theorem Area.ancestor (h : L.Area (i+k+1) N) (hz : z ∈ box N)
    {w : Site} {d : ↥(box (extent m k))}
    {hw : (i,child (extent m k) w d) ∈ L.nodes}
    (hb : Below L (.inr ⟨(i+k+1,z),h.root hz⟩)
      (.inr ⟨(i,child (extent m k) w d),hw⟩)) : w = z := by
  have hv := h.owner hz hb
  change (index 0 m)^[i+k+1+1-(i+1)] (child (extent m k) w d) = z at hv
  rwa [show i+k+1+1-(i+1)=k+1 by omega,index_child] at hv

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
