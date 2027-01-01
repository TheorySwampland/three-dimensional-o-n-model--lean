module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Fuse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Layer

/-! Each unprotected parent has a center mark. Regroup an actual vacancy expansion through the same disjoint output components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

theorem eligible (g : Geometry m H r u δ)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (hB : B.image (Block.index 0 m) ⊆ M) :
    ∀ y ∈ A \ M, marker m y ∈ distant (lattice H) (labels H U) B := by
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  refine mem_filter.mpr ⟨mem_labels.mpr ⟨?_,Register.singleton_connected g.positive.le _⟩,?_⟩
  · rw [marker,singleton_subset_iff,h]
    have he := Lift.marker_title m y
    rw [marker,Register.title_singleton] at he
    exact (singleton_injective he).symm ▸ hy
  apply Reference.Gas.Apart.flip
  refine (Register.apart_iff g.positive.le).mpr ?_
  intro x hx z hz
  obtain rfl := mem_singleton.mp hz
  refine Lift.marker_apart g (Register.singleton_connected g.positive.le _) ?_ (mem_singleton_self x)
  rw [Register.title_singleton,mem_singleton]
  rintro rfl
  exact hn (hB (mem_image_of_mem _ hx))

variable {G : Type} [AddCommMonoid G] [Module ℝ G]

def filled (m : ℕ) (A : Finset Site) (f : Marked → Finset Site → G) (p : Marked) : G :=
  ∑ V ∈ p.1.powerset with Vacancy m A p.2 V,
    f (Draw.part p V) (Register.output m (p.1 \ V))

theorem expand (g : Geometry m H r u δ)
    (hp : Includes m H S P) (hP : ∀ X ∈ P, Connected H X)
    (hd : D ⊆ S) (he : Available m H S D M) (ha : ∀ y ∈ A, marker m y ∈ D)
    (f : Marked → Finset Site → G) :
    (∑ p ∈ markedPackets H D, Draw.price p.1 • ∑ X ∈ (A \ output m p.2).powerset, f p X) =
    ∑ p ∈ attached m H S M, if p.1 ∈ packets H D then Draw.price p.1 •
      ∑ T ∈ packets H (outside m H P M p), ∑ c : Choice m H S T,
        Draw.cost c • filled m A f (fuse ⟨p,combined (ensemble c)⟩) else 0 := by
  rw [← marked g hp hP hd he]
  simp only [filled,smul_sum]
  exact vacancy_sum g ha f

local notation "S₀" => labels H U
local notation "D₀" => distant (lattice H) (labels H U) B
local notation "P₀" => labels H A

theorem expand_region (g : Geometry m H r u δ)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (hB : B.image (Block.index 0 m) ⊆ M) (f : Marked → Finset Site → G) :
    (∑ p ∈ markedPackets H D₀, Draw.price p.1 • ∑ X ∈ ((A \ M) \ output m p.2).powerset, f p X) =
    ∑ p ∈ attached m H S₀ M, if p.1 ∈ packets H D₀ then Draw.price p.1 •
      ∑ T ∈ packets H (outside m H P₀ M p), ∑ c : Choice m H S₀ T,
        Draw.cost c • filled m (A \ M) f (fuse ⟨p,combined (ensemble c)⟩) else 0 :=
  expand g (labels_include (fun i => (h i).mp)) (fun _ hx => (mem_labels.mp hx).2)
    (filter_subset _ _) (Draw.covers g hB) (eligible g h hB) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
