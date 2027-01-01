module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Select
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The combined support, marked assignment and price are preserved under the row bijection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}


open Translation.Packet (packets mem_packets)

def markedPackets (H : ℝ) (S : Finset (Finset Site)) : Finset Marked :=
  (packets H S).sigma fun _ => univ

theorem mem_markedPackets : p ∈ markedPackets H S ↔ p.1 ⊆ S ∧ Packet H p.1 := by
  simp only [markedPackets,mem_sigma,mem_packets,mem_univ,and_true]

def join (g : Geometry m H r u δ) (v : Rows m H S P) : ↥(markedPackets H S) :=
  ⟨combined (ensemble v.2),mem_markedPackets.mpr
    ⟨within v.2,(components v.2 ((blocks _).mem_families.mp v.1.property).2).packet g⟩⟩

theorem bijective (g : Geometry m H r u δ) (hp : Includes m H S P) :
    Function.Bijective (join (S := S) (P := P) g) := by
  constructor
  · rintro ⟨T,c⟩ ⟨U,d⟩ he
    have ht := components c ((blocks _).mem_families.mp T.property).2
    have hu := components d ((blocks _).mem_families.mp U.property).2
    have hh := ht.unique hu g (congrArg Subtype.val he)
    have htu : T = U := Subtype.ext (by rw [← outputs c,← outputs d,hh])
    subst U
    rw [choice_unique hh]
  rintro ⟨p,hp'⟩
  obtain ⟨hs,hd⟩ := mem_markedPackets.mp hp'
  obtain ⟨C,hc,rfl⟩ := decompose hd g
  obtain ⟨q,hq⟩ := select hc hs hp
  exact ⟨q,Subtype.ext (congrArg combined hq)⟩

theorem cost_eq (c : Choice m H S T) (g : Geometry m H r u δ)
    (ht : (blocks (lattice H)).Allowed T) : cost c = price (assemble c) := by
  have he : assemble c = univ.biUnion (fun Y : ↥T => (c Y).val.1) := by
    ext X
    simp only [mem_assemble,mem_biUnion,mem_univ,true_and]
  have hd : ((univ : Finset ↥T) : Set ↥T).PairwiseDisjoint (fun Y => (c Y).val.1) := by
    intro Y _ Z _ hn
    refine (components c ht).disjoint g (c Y).val (mem_ensemble.mpr ⟨Y,rfl⟩)
      (c Z).val (mem_ensemble.mpr ⟨Z,rfl⟩) ?_
    intro h
    apply hn
    exact Subtype.ext ((output_choice c Y).symm.trans
      ((congrArg (fun p : Marked => output m p.2) h).trans (output_choice c Z)))
  simp only [cost,price_product,he,prod_biUnion hd]

theorem partition_output (c : Choice m H S T) (g : Geometry m H r u δ)
    (ht : (blocks (lattice H)).Allowed T) :
    output m (combined (ensemble c)).2 = support T := by
  have h (Y : ↥T) := (components c ht).agrees g (mem_ensemble.mpr ⟨Y,rfl⟩)
  ext y
  constructor
  · intro hy
    obtain ⟨X,hX,hx⟩ := mem_output.mp hy
    obtain ⟨Y,hY⟩ := (mem_assemble (c := c)).mp hX
    apply subset_support Y.property
    rw [← output_choice c Y]
    exact mem_output.mpr ⟨X,hY,by rw [(h Y).title_eq hY]; exact hx⟩
  intro hy
  obtain ⟨Y,hY,hy⟩ := mem_support.mp hy
  exact (h ⟨Y,hY⟩).subset (m := m) (by rw [output_choice]; exact hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
