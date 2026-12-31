module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fine supports in a packet are the maximal connected pieces
of their union. Hence an unordered packet is determined by its
fine sites, with no factorial cost for a choice of ordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

theorem mem_support : x ∈ support D ↔ ∃ X ∈ D, x ∈ X := mem_biUnion

theorem mem_output : y ∈ output m D ↔ ∃ X ∈ D, y ∈ title m X := mem_biUnion

theorem subset_support (hX : X ∈ D) : X ⊆ support D :=
  fun _ hx => mem_support.mpr ⟨_,hX,hx⟩

theorem subset_output (m : ℕ) (hX : X ∈ D) : title m X ⊆ output m D :=
  fun _ hy => mem_output.mpr ⟨_,hX,hy⟩

theorem Packet.mono (h : Packet H D) (he : E ⊆ D) : Packet H E :=
  ⟨fun X hx => h.connected X (he hx),fun X hx Y hy => h.apart X (he hx) Y (he hy)⟩

theorem Packet.nonneg (h : Packet H D) (hX : X ∈ D) : 0 ≤ H := by
  have hc := h.connected _ hX
  obtain ⟨i,_,j,_,hij⟩ := hc.2 _ _ hc.1 hc.1 (union_self X).symm
  exact (norm_nonneg _).trans hij

theorem Packet.disjoint (h : Packet H D) : (D : Set (Finset Site)).PairwiseDisjoint id := by
  intro X hX Y hY he
  refine disjoint_left.mpr fun x hx hy => ?_
  have hh := h.apart X hX Y hY he x hx x hy
  rw [sub_self,norm_zero] at hh
  exact hh.not_ge (h.nonneg hX)

theorem Packet.support_card (h : Packet H D) : (support D).card = size D :=
  card_biUnion h.disjoint

open Translation.Vacuum (Pack cover blocks pieces)

theorem Packet.pack (h : Packet H D) : Pack (lattice H) (support D) D := by
  refine (blocks _).mem_families.mpr ⟨fun X hX => mem_filter.mpr
    ⟨mem_powerset.mpr (subset_support hX),Register.connected (h.connected _ hX)⟩,?_⟩
  intro X hX Y hY he
  by_contra hn
  exact he.elim hn (fun ha => ha ((apart_iff (h.nonneg hX)).mpr (h.apart X hX Y hY hn)))

theorem Packet.unique (h : Packet H D) (h' : Packet H E)
    (he : support D = support E) : D = E := by
  have hp := h.pack
  rw [he] at hp
  have he' : cover D = cover E := by
    have hh (C : Finset (Finset Site)) : cover C = support C := by
      ext; simp [cover,support]
    rw [hh,hh,he]
  exact Subset.antisymm (hp.included h'.pack he') (h'.pack.included hp he'.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
