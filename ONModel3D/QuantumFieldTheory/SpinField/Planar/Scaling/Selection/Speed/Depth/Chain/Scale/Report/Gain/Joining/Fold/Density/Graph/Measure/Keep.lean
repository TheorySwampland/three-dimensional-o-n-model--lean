module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Reserved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Touched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Closed

/-! Saving an original sphere through a sequence of cuts costs only the additional cap and touched labels. A later operation need not make its new fragment clear at the original sphere. -/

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

open Finset
variable {g g' : Sphere} {k : ℕ} {ι : Fin v.1}

theorem Reserved.increase (h : Reserved F b v₀ v g p) (hp : p ≤ P) :
    Reserved F b v₀ v g P := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS.trans hp,hs⟩

theorem Reserved.then_track (h : Reserved F b v₀ v g P) (h' : Tracked F b v v₁ p) :
    Reserved F b v₀ v₁ g (P+p) := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := h'
  refine ⟨S ∪ T,(card_union_le ..).trans (Nat.add_le_add hS hT),?_⟩
  intro q d hq
  rcases ht q d hq with hm | hm
  · exact Or.inl (mem_union.mpr (Or.inr hm))
  exact (hs q d hm).imp_left fun hq => mem_union.mpr (Or.inl hq)

theorem Reserved.inner (h : Reserved F b v₀ v g P)
    (hc : Room.Cut F.protect F.ratio.val v g' k ι) :
    Reserved F b v₀ (innerPart F.ratio.val g' v) g P :=
  h.then_track ((tracked F b v).inner hc)

theorem Reserved.outer (h : Reserved F b v₀ v g P)
    (hc : Room.Cut F.protect F.ratio.val v g' k ι) :
    Reserved F b v₀ (outerPart F.ratio.val F.ratio.property g' v) g P :=
  h.then_track ((tracked F b v).outer hc)

theorem Reserved.drop (h : Reserved F b v₀ v g P)
    (hc : Room.Cut F.protect F.ratio.val v g' k ι) :
    Reserved F b v₀ (unmark F.ratio.val F.ratio.property g' v) g P :=
  h.then_track ((tracked F b v).drop hc)

theorem Reserved.pattern (h : Reserved F b v₀ v g P) (f : Flow.Pattern)
    (τ : Spacing) (s : Sphere) :
    Reserved F b v₀ (Flow.join v (f.at τ s)) g (P+f.size) := by
  simpa only [zero_add] using h.then_track ((tracked F b v).pattern f τ s)

theorem Reserved.closed {r : ℕ} {x : Frame.Place r} {i : Fin x.1.1}
    (h : Reserved F b v₀ x.1 g P)
    (hc : Room.Cut F.protect F.ratio.val x.1 (F.gate x) k i)
    (a : Fin F.ends.count) (side : Bool) :
    Reserved F b v₀ (F.closed a side x) g
      (P + max (F.ends.inner a).size (F.ends.outer a).size) := by
  simpa only [zero_add] using h.then_track ((tracked F b x.1).closed hc a side)

theorem Reserved.yielded {r : ℕ} {x : Frame.Place r}
    (h : Reserved F b v₀ x.1 g P) (n : ℕ) :
    Reserved F b v₀ (F.yielded n x).1 g (P+F.touched x) := by
  simpa only [zero_add] using h.then_track ((tracked F b x.1).yielded n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
