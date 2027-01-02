module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Fragment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Open

/-! Dropping a seam introduces no new marked location. Closing either side with a template adds at most its listed number of ordinary points. -/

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
open Flow.Mark.Tree (nodes mem_nodes nodes_join)
variable {g : Sphere} {k : ℕ} {ι : Fin v.1}

theorem Tracked.inner (h : Tracked F b v₀ v P)
    (hc : Room.Cut F.protect F.ratio.val v g k ι) :
    Tracked F b v₀ (innerPart F.ratio.val g v) P := by
  refine h.sub fun i => ?_
  obtain ⟨l,_,_,hl,_⟩ := hc.left i
  exact ⟨l,hl⟩

theorem Tracked.outer (h : Tracked F b v₀ v P)
    (hc : Room.Cut F.protect F.ratio.val v g k ι) :
    Tracked F b v₀ (outerPart F.ratio.val F.ratio.property g v) P := by
  refine h.sub fun i => ?_
  obtain ⟨l,_,_,hl,_⟩ := hc.right i
  exact ⟨l,hl⟩

theorem Tracked.drop (h : Tracked F b v₀ v P)
    (hc : Room.Cut F.protect F.ratio.val v g k ι) :
    Tracked F b v₀ (unmark F.ratio.val F.ratio.property g v) P := by
  refine h.sub fun i => ?_
  let w := unmark F.ratio.val F.ratio.property g v
  have ht : w.2 i ∈ nodes w := mem_nodes.mpr ⟨i,rfl⟩
  rw [show nodes w = _ from nodes_join _ _] at ht
  rcases mem_union.mp ht with hi|hi
  · obtain ⟨a,ha⟩ := mem_nodes.mp hi
    obtain ⟨l,_,_,hl,_⟩ := hc.left a
    exact ⟨l,ha ▸ hl⟩
  obtain ⟨a,ha⟩ := mem_nodes.mp hi
  obtain ⟨l,_,_,hl,_⟩ := hc.right a
  exact ⟨l,ha ▸ hl⟩

theorem Tracked.pattern (h : Tracked F b v₀ v P) (f : Flow.Pattern) (τ : Spacing) (g : Sphere) :
    Tracked F b v₀ (Flow.join v (f.at τ g)) (P+f.size) := by
  obtain ⟨S,hS,hr⟩ := h
  let W := f.at τ g
  let T := univ.image (fun i : Fin W.1 => (W.2 i).pin)
  have hT : T.card ≤ f.size := card_image_le.trans (card_univ.trans (Fintype.card_fin _)).le
  refine ⟨S ∪ T,(card_union_le ..).trans (Nat.add_le_add hS hT),fun q d hq => ?_⟩
  obtain ⟨i,hi⟩ := hq
  let y := (Flow.join v W).2 i
  have hy : y ∈ nodes (Flow.join v W) := mem_nodes.mpr ⟨i,rfl⟩
  rw [nodes_join] at hy
  rcases mem_union.mp hy with h₁|h₁
  · obtain ⟨l,hl⟩ := mem_nodes.mp h₁
    exact (hr q d ⟨l,hl.symm ▸ hi⟩).imp_left (fun u => mem_union.mpr (Or.inl u))
  obtain ⟨l,hl⟩ := mem_nodes.mp h₁
  have hw : AtScale b.unit F.ratio.val (W.2 l) q d := hl.symm ▸ hi
  have he : q = (W.2 l).pin := hw.1
  exact Or.inl (mem_union.mpr (Or.inr (he.symm ▸ mem_image_of_mem _ (mem_univ l))))

theorem Tracked.closed {r : ℕ} {x : Frame.Place r} {i : Fin x.1.1}
    (h : Tracked F b v₀ x.1 P)
    (hc : Room.Cut F.protect F.ratio.val x.1 (F.gate x) k i)
    (a : Fin F.ends.count) (side : Bool) :
    Tracked F b v₀ (F.closed a side x) (P + max (F.ends.inner a).size (F.ends.outer a).size) := by
  cases side with
  | false =>
    exact ((h.outer hc).pattern (F.ends.inner a) F.ends.unit (F.gate x)).increase
      (Nat.add_le_add_left (le_max_left ..) _)
  | true =>
    exact ((h.inner hc).pattern (F.ends.outer a) F.ends.unit (F.gate x)).increase
      (Nat.add_le_add_left (le_max_right ..) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
