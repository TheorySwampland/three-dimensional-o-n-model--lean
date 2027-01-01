module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Launchable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Room
import Mathlib.Tactic.Positivity

/-! The smaller and larger trials use exactly the same first register and the same deletion on its visible supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant pieces)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

variable {A : Type} [MeasurableSpace A] {U U' : Tilt A} {V Z : Finset Site}
    {R : Register Site} {x y : Site} {j k : ℕ} {B : ℝ}

def root (m : ℕ) (M V : Finset Site) := (M ∪ V).image (Block.index 0 m)

theorem first_eq (hr : R.parent 0 = Block.index 0 m) (hs : R.stops 1 = ∅) (V : Finset Site) :
    (firstRegister R m V).current 1 = root m (R.current 0) V := by
  have hy : record R 0 (fun i => {i}) V = firstRegister R m V := by
    unfold record firstRegister
    apply congrArg (Joining.Precision.Partition.next R 0)
    ext
    simp only [mem_biUnion,Attach.send,mem_image,mem_singleton,hr,exists_eq_left]
    simp only [eq_comm]
  rw [← hy,current_record _ _ _ _ hs,hr,root]
  ext
  simp [mem_image,mem_union]

theorem root_inside (geo : Geometry m H r u δ)
    (hm : inside (R.current 0) B) (hb : (k+1:ℝ)*H ≤ B) (hb' : (m:ℝ) ≤ B)
    (h : V ∈ Attach.starts (grid Z geo.positive.le) R Z) (hk : V.card ≤ k) :
    inside (root m (R.current 0) V) B := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine shrink geo hb' ?_
  rcases mem_union.mp hy with hy|hy
  · exact (hm y hy).trans (le_mul_of_one_le_left
      ((Nat.cast_nonneg (α := ℝ) m).trans hb') one_le_two)
  exact near_norm (first_near geo.positive.le h hk hy) hm hb

theorem remote_iff (hH : 0 ≤ H) :
    x ∈ Attach.remote U (grid U.zone hH) M V ↔ x ∈ U.zone ∧
      ∀ y ∈ M ∪ V, H < ‖x-y‖ := by
  rw [Attach.remote,far (S := U.zone) (J := grid U.zone hH) Subset.rfl,grid_contact,
    available,mem_filter,apart_iff hH]
  simp only [mem_singleton,forall_eq,mem_union]

theorem remaining_subset (hH : 0 ≤ H) :
    remaining U hH R V ⊆ pieces (lattice H) U.zone := by
  rw [remaining,Attach.remote,far (S := U.zone) (J := grid U.zone hH) Subset.rfl]
  intro X hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hx).trans (filter_subset _ _)),ha⟩

theorem first_shared (hH : 0 ≤ H) (R : Register Site) (V : Finset Site)
    (hu : fringe m H k M ⊆ U.zone) (hu' : fringe m H k M ⊆ U'.zone) :
    Shared m H k (pieces (lattice H) U.zone) (pieces (lattice H) U'.zone) M
      (remaining U hH R V) (remaining U' hH R V) := by
  refine ⟨remaining_subset hH,remaining_subset hH,?_⟩
  intro X hx
  simp only [remaining,pieces,mem_filter,mem_powerset]
  refine and_congr_left' ⟨fun h x hX => (remote_iff hH).mpr
    ⟨hu' (hx hX),((remote_iff hH).mp (h hX)).2⟩,fun h x hX => (remote_iff hH).mpr
    ⟨hu (hx hX),((remote_iff hH).mp (h hX)).2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
