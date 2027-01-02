module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Fragment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Touch

/-! Yielding a magnetic point changes only its own reference. Count the possible new labels by the original number of touching points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

variable {τ' : Spacing}

open Finset

theorem refined (hi : AtScale τ B (i.refine τ') q d) (h : i.marks = 0) :
    q = (i.refine τ').pin := by
  rcases i with i | ⟨z,r,n⟩
  · exact hi.1
  exact False.elim (Nat.succ_ne_zero n h)

theorem Tracked.points (h : Tracked F b v₀ v P) (r : Spacing) (g : Sphere) :
    Tracked F b v₀ (each (Flow.yield F.protect r) g v) (P+touching F.protect (v,g)) := by
  obtain ⟨S,hS,hr⟩ := h
  let U := sift (Touches F.protect) g v
  let T := univ.image (fun i : Fin U.1 => ((U.2 i).refine r).pin)
  have hT : T.card ≤ touching F.protect (v,g) :=
    card_image_le.trans (card_univ.trans (Fintype.card_fin _)).le
  refine ⟨S ∪ T,(card_union_le ..).trans (Nat.add_le_add hS hT),fun q d hq => ?_⟩
  obtain ⟨i,hi⟩ := hq
  change AtScale b.unit F.ratio.val (Flow.yield F.protect r g (v.2 i)) q d at hi
  rw [Flow.yield] at hi
  split at hi
  · rename_i hp
    obtain ⟨l,hl⟩ := Room.back_surj hp
    have he : U.2 l = v.2 i := (Room.sift_back _ _ _ _).trans (congrArg v.2 hl)
    have ha : q = ((U.2 l).refine r).pin := by
      rw [he]
      exact refined hi hp.1
    exact Or.inl (mem_union.mpr (Or.inr (ha.symm ▸ mem_image_of_mem _ (mem_univ l))))
  exact (hr q d ⟨i,hi⟩).imp_left (fun u => mem_union.mpr (Or.inl u))

theorem Tracked.yielded {r : ℕ} {x : Frame.Place r} (h : Tracked F b v₀ x.1 P) (n : ℕ) :
    Tracked F b v₀ (F.yielded n x).1 (P+F.touched x) :=
  h.points (F.finer n) x.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
