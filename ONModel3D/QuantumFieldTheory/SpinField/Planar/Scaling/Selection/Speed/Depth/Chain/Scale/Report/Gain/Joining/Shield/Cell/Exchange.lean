module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Share
import Mathlib.Tactic.Linarith

/-! The bulk formula on a fresh letter, including the legality test of the actual glued kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}
open Network.Flow.Room (of_fit tag)
open Trace.Component.Diamond (Gate Ready Natural)
open Transfer (openValue Values)
variable {q : Flow.Sphere} {n : ℕ} {W V : Values} {s : ℝ}
    {o' : Flow.Family}
open Trace.Component.Diamond (order selected drop_added inside_same outside_added)
open Passage (SiteInput)
open Transfer (localValue)
open Trace.Component (points)
open Trace.Component.Region (domain_iff cap_lower pit_le)
open Transfer.Bulk (ball display)
variable {Q : Site → Values}

variable (hm : Room.Ample F T K) (hs : Contact.Setup F T u) (hb : Size F u r b)
    (hg : u+v < r) (hgap : F.protect*b ≤ margin r u v)
    (hi : i ∉ X) (hX : X ⊆ U) (hi' : i ∈ U)
    (hw : Carrier F u r X w) (hp : Carrier F v r {i} p)
    (hW : Natural F u r U W) (hQ : Natural F u r U (Q i))
    (d : Transfer.Vector F) (D : Transfer.Dual F) (L : Table.Map ℕ)

include hm hs hb hg hgap hi hX hi' hw hp hW hQ

theorem core_display (hy : y ∈ core r u v i) :
    display F T b r Set.univ W Q d D L (Flow.join w p) y =
      display F T b r Set.univ W (fun x => Cell.attach F w (Q x)) d D L p y := by
  have hu := (room hs.fit hb).le
  have h := Cell.partition hb.spacing hu hg hi hX hi'
  have h₀ := site_eq hb.spacing hu hg hy
  have h₁ := moat (v := v) hb.spacing hw hi
  exact (inner_distance h₁ hg hgap hy).read hm hs hb
    (hp.enlarge (by linarith only [margin_pos hg]) (Subset.refl _)) (h₁.thick hg)
    (wide hu hg) h.snd (hw.enlarge h.left h.fst) (together h hw hp)
    (by rw [nodes_join,union_comm]) (h₀.symm ▸ hi') hW (by rw [h₀]; exact hQ) d D L

theorem edge_display (hy : y ∉ core r u v i) (h₀ : site r y = i) :
    display F T b r Set.univ W Q d D L (Flow.join w p) y =
      display F T b r Set.univ W (fun x => Cell.attach F p (Q x)) d D L w y := by
  have h := Cell.partition hb.spacing (room hs.fit hb).le hg hi hX hi'
  exact (outer_distance hp hg hgap hy).read hm hs hb
    hw (Trace.Component.Region.remote h hp) h.left h.fst
    (hp.enlarge h.right h.snd) (together h hw hp) (nodes_join ..)
    (h₀.symm ▸ hi') hW (by rw [h₀]; exact hQ) d D L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
