module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Update

/-! The microscopic remote set need only delete objects meeting the new mark. The parent titles of all missing supports indeed meet this mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (pieces)
open Attach (remote)

variable {R : Register Site} {A : Type} [MeasurableSpace A] (U : Tilt A)

def firstRegister (R : Register Site) (m : ℕ) (V : Finset Site) :=
  Joining.Precision.Partition.next R 0 (V.biUnion fun i => {Block.index 0 m i})

theorem first_mark (hr : R.parent 0 = Block.index 0 m) (V : Finset Site) :
    (R.current 0 ∪ V).image (Block.index 0 m) ⊆ (firstRegister R m V).current 1 := by
  have he := sent R 0 (fun i => {i}) V
  have hy : record R 0 (fun i => {i}) V = firstRegister R m V := by
    unfold record firstRegister
    apply congrArg (Joining.Precision.Partition.next R 0)
    ext
    simp only [mem_biUnion,Attach.send,mem_image,mem_singleton,hr,exists_eq_left]
    simp only [eq_comm]
  rw [hy,hr] at he
  convert he using 1
  ext
  simp [mem_image,mem_union]

theorem far {X : Type} {J : Mesh X} {S : Finset X} (hs : S ⊆ J.cells) (M V : Finset X) :
    Joining.Precision.Partition.free (J.neighbors S (fun i => {i}))
      (J.hits S (fun i => {i}) M) S V = Vacuum.available (Attach.contact J) (fun i => {i}) S (M ∪ V) := by
  have hh : ∀ i ∈ S, ({i}:Finset X) ⊆ J.cells :=
    fun _ hi => singleton_subset_iff.mpr (hs hi)
  rw [← Attach.mesh_edges hh,← Attach.mesh_hits hh]
  ext x
  rw [Vacuum.free_iff (fun i _ => singleton_nonempty i),Vacuum.available,mem_filter]
  simp [Gas.Apart,mem_union]

theorem distant_subset (hH : 0 ≤ H) (V : Finset Site) :
    distant (lattice H) (pieces (lattice H) U.zone) (M ∪ V) ⊆
      pieces (lattice H) (remote U (grid U.zone hH) M V) := by
  rw [remote,far (S := U.zone) (J := grid U.zone hH) Subset.rfl,grid_contact]
  intro X hX
  obtain ⟨hx,ha⟩ := mem_filter.mp hX
  obtain ⟨hs,hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_powerset.mpr fun x h => ?_,hc⟩
  exact mem_filter.mpr ⟨mem_powerset.mp hs h,fun i hi j hj => by
    rw [mem_singleton] at hi
    subst i
    exact ha x h j (by simpa only [mem_union] using hj)⟩

theorem first_available (g : Geometry m H r u δ) (hr : R.parent 0 = Block.index 0 m)
    (V : Finset Site) :
    available (lattice H) (title m) (pieces (lattice H) U.zone)
        ((firstRegister R m V).current 1) ⊆
      pieces (lattice H) (remote U (grid U.zone g.positive.le) (R.current 0) V) :=
  (covers g (fun _ => piece_connected g.positive.le) (first_mark hr V)).trans
    (distant_subset U g.positive.le V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
