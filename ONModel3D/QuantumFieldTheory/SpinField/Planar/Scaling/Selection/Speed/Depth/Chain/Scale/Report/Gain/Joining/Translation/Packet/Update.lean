module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Budget
import Mathlib.Tactic.Linarith

/-! Every deleted support from the preceding layer has a title meeting the new mark, even after compressing the smaller supports to one site. -/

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

variable {R : Register Site} {j : ℕ}

theorem covers (g : Geometry m H r u δ) (hs : ∀ X ∈ S, Connected H X)
    {M' : Finset Site} (hm : M.image (Block.index 0 m) ⊆ M') :
    available (lattice H) (title m) S M' ⊆ distant (lattice H) S M := by
  intro X hX
  obtain ⟨hx,ha⟩ := mem_filter.mp hX
  refine mem_filter.mpr ⟨hx,?_⟩
  by_contra hn
  obtain ⟨x,hi,y,hj,h⟩ := (contact_iff g.positive.le).mp hn
  have hy : title m {y} ⊆ M' := by
    rw [title_singleton,singleton_subset_iff]
    exact hm (mem_image_of_mem _ hj)
  refine first_contact g (hs X hx) (singleton_connected g.positive.le y) hi
    (mem_singleton_self y) ?_ (ha.restrict Subset.rfl hy)
  linarith only [h,mul_le_mul_of_nonneg_left g.broad g.positive.le]

def record {X I : Type} (R : Register X) (j : ℕ) (U : I → Finset X) (V : Finset I) :=
  Joining.Precision.Partition.next R j (V.biUnion (Attach.send R j U))

theorem sent {X I : Type} (R : Register X) (j : ℕ) (U : I → Finset X) (V : Finset I) :
    ((R.current j ∪ V.biUnion U).image (R.parent j)) ⊆ (record R j U V).current (j+1) :=
  Attach.send_subset R j U V

theorem send_size {X I : Type} (R : Register X) (j : ℕ) (U : I → Finset X) (i : I) :
    (Attach.send R j U i).card ≤ (U i).card := card_image_le

def advance (R : Register Site) (j m : ℕ) (V : Finset (Finset Site)) :=
  record R j (title m) V

theorem update (g : Geometry m H r u δ) (hp : ∀ X ∈ P, Connected H X)
    (hr : R.parent j = Block.index 0 m) (V : Finset (Finset Site)) :
    available (lattice H) (title m) P ((advance R j m V).current (j+1)) ⊆
      distant (lattice H) P (R.current j ∪ output m V) := by
  refine covers g hp ?_
  rw [← hr]
  convert sent R j (title m) V using 1
  ext
  simp only [mem_image,mem_union,mem_biUnion,output]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
