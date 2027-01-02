module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Extend

/-! A symmetric table displays its own multilinear section. For a reverse history this uses only the symmetry of its residual, with no finite-volume equation for the measured chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber point)
open Precision.Circuit
open Precision.Circuit.Board (RoomFor)
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open Mask (sectionMap blank)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ : Wide} {r u v w : ℝ}
    {L X Y Z V : Finset Site} {i : Site}
    {R : Table.Map (Fiber F w r V)} (hR : Symmetric θ R)
    (hr : 0 < r) (hw : r/2 ≤ w) (hp : 1 ≤ F.protect) (hs : r/2 < 1/2)
    {p : Site → Space F (r/2) r {0}}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

include hR in
theorem displayed : Displays θ R (sectionMap hr hw hp hs θ R) := by
  intro p a ha
  exact ha.same (Arranged.layout θ p V.equivFin.symm hr hw hp hs) R hR

variable {M : Space F u r X} {B : Space F v r Y}
    (hM : Arranged θ p M) (hB : Arranged θ p B)
    (h : RoomFor r u v w X Y V) (hd : Disjoint X Y)

include hR hM hB hd in
theorem localized (hb : ∀ i ∈ V \ (X ∪ Y), p i = blank F θ r) :
    N.eval _ (h.glue θ M B) R =
      sectionMap hr hw hp hs θ R (fun i => p i.val) := by
  obtain ⟨y,hy,hy'⟩ := Mask.vacancy hr hp hs p hb
  have ha := Arranged.layout θ p (X ∪ Y).equivFin.symm hr le_rfl hp hs
  have hx := union_subset h.fst h.snd
  have h₀ : Disjoint (X ∪ Y) (V \ (X ∪ Y)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  let h₁ := room hr hw hx
  have hh := ha.glue hy' h₀ (union_sdiff_of_subset hx) h₁
  refine Eq.trans ?_ (displayed hR hr hw hp hs p _ hh)
  obtain ⟨f,hf,rfl,hf'⟩ := hM
  obtain ⟨g,hg,rfl,hg'⟩ := hB
  obtain ⟨k,hk,hk₀,hk'⟩ := ha
  rw [← hk₀]
  have ht : Tested ((N.eval _).flip R) := ⟨R,fun _ => rfl⟩
  refine Action.read (P := fun _ : Site => Fiber F (r/2) r {0})
    (fun _ => Support.unit F (r/2) r {0}) (fun _ => point θ)
    (fun _ _ _ => Calibration.Parent.on_points θ)
    ((hf.product hg hd).move (h.fuse θ) (fun _ => h.tested θ))
    hk ht (tested_left h₁ θ ht (point θ y)) ?_ p
  intro q
  obtain ⟨a,ha₀,ha₁⟩ := hf' q
  obtain ⟨b,hb₀,hb₁⟩ := hg' q
  obtain ⟨c,hc₀,hc₁⟩ := hk' q
  change N.eval _ (h.glue θ (f _) (g _)) R = N.eval _ (h₁.glue θ (k _) (point θ y)) R
  rw [ha₀,hb₀,hc₀,h.point,h₁.point]
  refine points θ ?_ R hR
  change nodes (Flow.join a.val b.val) = nodes (Flow.join c.val y.val)
  rw [nodes_join,nodes_join,ha₁,hb₁,hc₁,hy,union_empty,union_biUnion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning
end
