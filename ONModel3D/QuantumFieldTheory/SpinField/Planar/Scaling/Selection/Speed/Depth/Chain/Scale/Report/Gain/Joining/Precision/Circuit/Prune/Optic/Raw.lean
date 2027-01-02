module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Pole

/-! The raw thin-width reading on the selected sphere uses the original pointwise physical stamp on the chosen common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (Room)
open Shield.Spectator.Placed (Far)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u w c γ : ℝ} {n j : ℕ}
    {M : Model G} (pole : Atlas.Space) (hz : ‖pole‖ = 1)

set_option maxHeartbeats 1100000
open Calibration.High.Interpret (Stamp)
open Placement (Layout)
variable [Fintype κ] {η θ : Wide} {o : F.Tables} {v : Table.Map F.Tone}
    {u₀ : ℝ} {h : Slot.Room F u₀ η γ} (p : Stamp h c o v)
    (L : Layout F u w j) (P : Slot.Local F w) (hf : Far L P.val)
    (y : Fin j → Slot.Local F u)

local notation "P₀" => Flow.join P.val (Subtype.val (L.assemble y))
local notation "J₀" => Graph.single pole hz (Flow.join P.val (Subtype.val (L.assemble y)))
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Record.Arc
open Surface.Extension (read)
variable (hu : u < 1/2) (hw : w < 1/2)
    {b : Mark.Book κ} {o₀ : G.Tables} {t : Grade.Gain G o₀}
    {ξ : Wide} {Y : ℝ → Table.Map G.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ C A R x : ℝ}
    (E : Surface.Extension.Input t ξ Y D δ Δ R) (q : Grade.Raw t b ξ C A Δ)
    (hxs : Surface.Extension.Fits Y D δ x q) (hx : |x| < R)
    (hb : p.b = b) (hL : p.L = q.L) (hD : p.D = q.D)
    (r : Fits M F w n) (hG : Fit G)

include hxs hx hG r in
theorem chosen (z : Slot.Local F w) :
    read x (E.value b M (Graph.single pole hz z.val)) =
      (Graph.single pole hz z.val).value pole b q.L q.D G := by
  let a : Label.State Unit Unit F w 1 {0} := (Label.start (),Support.single 1 z)
  have he := E.raw_pole r hG q hxs hx pole hz a
  change read x (E.value b M (Graph.single pole hz (Slot.shrinkBy (Slot.scale G 0) z.val))) =
    (Graph.single pole hz (Slot.shrinkBy (Slot.scale G 0) z.val)).value pole b q.L q.D G at he
  rwa [unchanged] at he

variable {o' : F.Tables} (he : Flow.value F.cost F.period_pos (F.put o η.width v) η.width =
    Flow.value F.cost F.period_pos o' θ.width)

include hxs hx hb hL hD hf he hG r in
theorem raw :
    Visit.test θ o' h.fit.one hw P.val (L.product θ h.fit.one hu (fun i => Slot.point θ (y i))) =
      c^Flow.count (P₀).2 * read x (E.value b M (J₀)) := by
  have ha := point pole hz p L P hf y hu hw he r hG
  rw [hb,hL,hD] at ha
  exact ha.trans (congrArg (c^Flow.count (P₀).2 * ·)
    (chosen pole hz E q hxs hx r hG ⟨_,assembled L P hf y⟩).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
