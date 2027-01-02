module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Distance

/-! An insertion whose center lies in the common region can be evaluated on the active word first. The passive word reenters only at the final test. -/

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

theorem Distant.read (h : Distant F b y p) (hm : Room.Ample F T K)
    (hs : Contact.Setup F T u) (hb : Size F u r b)
    (hw : Carrier F s r X w) (hv : Trace.Component.Remote F s r X p)
    (hs' : s ≤ u) (hX : X ⊆ U) (hp : Carrier F u r U p)
    (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes p)
    (hy : site r y ∈ U)
    (hW : Natural F u r U W) (hQ : Natural F u r U (Q (site r y)))
    (d : Transfer.Vector F) (D : Transfer.Dual F) (L : Table.Map ℕ) :
    display F T b r Set.univ W Q d D L z y =
      display F T b r Set.univ W (fun x => Cell.attach F p (Q x)) d D L w y := by
  have hd := h.domain hs.fit hb he T
  rw [display,display,Set.inter_univ]
  by_cases hu : (w,y) ∈ Transfer.Bulk.domain F T
  · have R := Transfer.Bulk.site_input hm hs hb (hw.enlarge hs' hX) hu
    have S := Transfer.Bulk.site_input hm hs hb hz (hd.mpr hu)
    have hq := h.ball_eq hs.fit hb he T
    rw [insert_eq_of_mem hy] at R
    rw [insert_eq_of_mem hy,hq] at S
    have h₁ := (h.away hs.fit hb T w).local hs hp hv hW hQ d D L R S hw he
    rw [Set.indicator_of_mem hu,Set.indicator_of_mem (hd.mpr hu)]
    dsimp only
    rw [Transfer.Bulk.mass,Transfer.Bulk.mass,hq,h₁]
  rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem (mt hd.mp hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
