module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Partition

/-! Glue compatible site choices and recover every restriction from the combined marking. -/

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


def Agrees (p q : Marked) : Prop :=
  p.1 ⊆ q.1 ∧ ∀ X ∈ p.1, pick p.2 X = pick q.2 X

theorem Agrees.eq_of_fst (hp : Agrees p a) (hq : Agrees q a) (he : p.1 = q.1) : p = q := by
  obtain ⟨D,v⟩ := p
  obtain ⟨E,w⟩ := q
  change D = E at he
  subst E
  have hv : v = w := by
    funext X
    have hh : pick v X.val = pick w X.val :=
      (hp.2 _ X.property).trans (hq.2 _ X.property).symm
    exact Subtype.ext (by simpa only [pick,dite_eq_left X.property] using hh)
  rw [hv]

theorem Agrees.title_eq (h : Agrees p q) (hX : X ∈ p.1) :
    title m p.2 X = title m q.2 X := by
  rw [title,title,h.2 _ hX]

theorem Agrees.output_eq (h : Agrees p q) :
    output m p.2 = p.1.biUnion (title m q.2) :=
  biUnion_congr rfl fun _ hi => h.title_eq hi

theorem Agrees.subset (h : Agrees p q) : output m p.2 ⊆ output m q.2 := by
  rw [h.output_eq]
  exact biUnion_subset_biUnion_of_subset_left _ h.1

def part (p : Marked) (D : Finset (Finset Site)) : Marked :=
  if h : D ⊆ p.1 then ⟨D,restrict h p.2⟩ else p

theorem part_fst (h : D ⊆ p.1) : (part p D).1 = D := by rw [part,dite_eq_left h]

theorem part_agrees (h : D ⊆ p.1) : Agrees (part p D) p := by
  rw [part,dite_eq_left h]
  exact ⟨h,fun _ hx => restrict_pick h p.2 hx⟩

def combined (C : Finset Marked) : Marked :=
  ⟨domain C,fun X => ⟨_,pick_mem (mem_domain.mp X.property).choose.2 (mem_domain.mp X.property).choose_spec.2⟩⟩

theorem combined_fst (C : Finset Marked) : (combined C).1 = domain C := rfl

theorem combined_agrees (h : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Disjoint p.1 q.1)
    (hp : p ∈ C) : Agrees p (combined C) := by
  refine ⟨fun _ hx => mem_domain.mpr ⟨p,hp,hx⟩,fun X hx => ?_⟩
  have hd : X ∈ domain C := mem_domain.mpr ⟨p,hp,hx⟩
  let q := (mem_domain.mp hd).choose
  have hq : q ∈ C ∧ X ∈ q.1 := (mem_domain.mp hd).choose_spec
  have he : p = q := Classical.byContradiction fun hn => disjoint_left.mp (h p hp q hq.1 hn) hx hq.2
  unfold pick
  rw [dite_eq_left (show X ∈ p.1 from hx),dite_eq_left (show X ∈ (combined C).1 from hd)]
  have hv := congrArg (fun z : Marked => pick z.2 X) he
  rw [pick,dite_eq_left hx] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
