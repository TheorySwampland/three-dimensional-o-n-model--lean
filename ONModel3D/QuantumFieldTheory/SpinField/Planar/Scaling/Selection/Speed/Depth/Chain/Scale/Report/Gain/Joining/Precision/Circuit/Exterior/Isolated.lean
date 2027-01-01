module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Switch

/-! An isolated singleton in a marked component has an open socket in the common placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Packet Isolated fine width_real position source zoom anchor)
open Turn
open Cluster (Scheme site)
open Initial.Window (shrink reduced)

variable {H δ q : ℝ} {a m k : ℕ} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (h : Room F u η γ)
    {w : Draw.Mark D} (hc : Draw.Cluster m H w)

local notation "v₀" => r*(1/2+δ)

theorem source_one (hi : Isolated m H D X) : source m H D X = {0} :=
  ite_eq_left hi

theorem anchored (hi : Isolated m H D X) : X = {anchor X} := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hi.1
  rw [Register.anchor_singleton]

include h in
theorem open_at (i : Fin D.card) (hi : Isolated m H D (site hc.1 i)) :
    Open (Draw.placement g hc.1 w) i := by
  have hx := (hc.1.enumerate i).property
  let z := anchor (site hc.1 i)
  have hz : z ∈ site hc.1 i := Register.anchor_mem (hc.1.connected _ hx).1
  have he : (Draw.placement g hc.1 w).center i = fine m r z :=
    ite_eq_left hi
  have hs : (Draw.placement g hc.1 w).scale i = scale F a :=
    ite_eq_left hi
  constructor
  · refine ⟨Block.index 0 m z,Draw.subset_output m w hx ?_,?_⟩
    · change Block.index 0 m z ∈ Draw.title m w (site hc.1 i)
      rw [anchored hi,Draw.title_singleton m w ((anchored hi) ▸ hx)]
      exact mem_singleton_self _
    rw [he,hs]
    exact center_inside g h z
  intro j hj x hX
  rw [he,hs]
  have hne : site hc.1 i ≠ site hc.1 j :=
    fun eq => hj (hc.1.enumerate.injective (Subtype.ext eq.symm))
  exact clear_other g h hc.1 hi (hc.1.enumerate j).property hne hz hX

theorem isolated_entry (hi : Isolated m H D X) (x : Bundle.Pair F u r) (q : ℝ) :
    Cluster.entry F u r q m H D X x = input r (source_one hi) (x.2 (anchor X)) := by
  have aux {Z : Finset Site} (e : Z = {0}) (L : Bundle.Pair F u r →L[ℝ] Mass F u) :
      Cluster.castMap e.symm ((Support.toSingle r).comp L) x = input r e (L x) := by
    subst Z
    rfl
  rw [Cluster.entry,dite_eq_left hi]
  exact aux (source_one hi) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
