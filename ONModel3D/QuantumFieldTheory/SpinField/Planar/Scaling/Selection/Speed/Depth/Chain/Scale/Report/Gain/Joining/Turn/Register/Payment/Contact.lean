module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Attached

/-! Lift attachment and the register update to the finite set of realized labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets mem_packets grid capacity grid_capacity)
open Translation.Vacuum (edges hits distant)
open Shield.Frontier.Letter (Mesh Register Attached)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Partition (Region Objects Grouped payment value)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z ℓ : ℝ}
    {S P D V T : Objects} {M X : Region} {p q : Marked}
    {R : Register Site} {v : ℕ → ℝ}


def visible (S : Objects) (m : ℕ) := (atoms S).biUnion (label m)

def accepted (m : ℕ) (H : ℝ) (S : Objects) (M : Region) :=
  (atoms S).powerset.filter
    (Attached (edges (lattice H) (label m) (atoms S)) (Translation.Vacuum.hits (lattice H) (label m) (atoms S) M))

theorem accepted_eq (S : Objects) (m : ℕ) (hH : 0 ≤ H) (M : Region) :
    let J := grid (visible S m) hH
    accepted m H S M = (atoms S).powerset.filter
      (Attached (J.neighbors (atoms S) (label m)) (J.hits (atoms S) (label m) M)) := by
  let J := grid (visible S m) hH
  have hs : ∀ i ∈ atoms S, label m i ⊆ J.cells := fun i hi => subset_biUnion_of_mem _ hi
  rw [accepted,← Translation.Packet.grid_contact (visible S m) hH,
    Translation.Attach.mesh_edges hs,Translation.Attach.mesh_hits hs]

theorem accepted_code (hp : p ∈ attached m H S M) : code p ∈ accepted m H S M := by
  obtain ⟨hs,ha⟩ := mem_attached.mp hp
  have hc := code_subset hs
  refine mem_filter.mpr ⟨mem_powerset.mpr hc,?_⟩
  intro U hu hn
  have hU : U.image Prod.fst ⊆ p.1 := (image_mono Prod.fst hu).trans (projection p).subset
  have hx (X) (h : X ∈ U.image Prod.fst) : tag p X ∈ U := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨Y,_,rfl⟩ := mem_image.mp (hu hi)
    exact hi
  obtain ⟨X,hX,hh⟩ := ha _ hU (hn.image Prod.fst)
  refine ⟨tag p X,hx _ hX,?_⟩
  have hi := hc (hu (hx X hX))
  rcases hh with hr|⟨Y,hY,hn,hE⟩
  · exact .inl (mem_filter.mpr ⟨hi,(mem_filter.mp hr).2⟩)
  exact .inr ⟨tag p Y,mem_image_of_mem _ hY,fun h => hn (mem_image_of_mem Prod.fst h),
    mem_filter.mpr ⟨hi,(mem_filter.mp hE).2⟩⟩

theorem label_card {i : Atom} (hi : i ∈ atoms S) (m : ℕ) : (label m i).card ≤ i.1.card := by
  rw [label]
  split
  · rw [card_singleton]
    exact card_pos.mpr ⟨_,(mem_atoms.mp hi).2⟩
  exact card_image_le

def advanceRegister (R : Register Site) (j m : ℕ) (p : Marked) :=
  Translation.Packet.record R j (label m) (code p)

theorem code_output (p : Marked) (m : ℕ) : (code p).biUnion (label m) = output m p.2 := by
  ext y
  rw [mem_biUnion,mem_output]
  constructor
  · rintro ⟨i,hi,hy⟩
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    exact ⟨X,hX,hy⟩
  rintro ⟨X,hX,hy⟩
  exact ⟨tag p X,mem_image_of_mem _ hX,hy⟩

theorem update (g : Geometry m H r u δ) (hr : R.parent j = Block.index 0 m) (p : Marked) :
    Available m H P (distant (lattice H) P (R.current j ∪ output m p.2))
      ((advanceRegister R j m p).current (j+1)) := by
  apply covers g
  rw [← hr,← code_output]
  refine Subset.trans ?_ (Translation.Packet.sent R j (label m) (code p))
  intro y hy
  simpa only [mem_image,mem_union,mem_biUnion] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
