module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Room

/-! The true physical stamp evaluates the union of the retained graph and every free slot, with its exact mark multiplicity. -/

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

omit [Fintype κ] in
include hf in
theorem assembled : Slot.ValidLocal F w (P₀) :=
  Placement.local_join P.property (L.assemble y).property (fun i k => Or.inl (hf.apart y i k))

omit [Fintype κ] in
include hf in
theorem registered (r : Fits M F w n) :
    M.Valid Atlas.Cell.center (1/(n:ℝ)) (Finset.univ : Finset (Atlas.Cell n)) (J₀) :=
  valid pole hz r ⟨_,assembled L P hf y⟩

include hf in
theorem stamp (r : Fits M F w n) (hG : Fit G) :
    (J₀).value pole p.b p.L p.D G = p.V (P₀) := by
  have h₀ := assembled L P hf y
  rw [Graph.on_chart,← Start.Stitch.state (r.protect hG) r.ratio.symm hG p.b p.L p.D h₀.1]
  exact (p.b.state_eq p.L p.D p.printed h₀.1 h₀.2.1).symm

variable (hu : u < 1/2) (hw : w < 1/2)
    {o' : F.Tables} (he : Flow.value F.cost F.period_pos (F.put o η.width v) η.width =
      Flow.value F.cost F.period_pos o' θ.width)

include hf he in
theorem point (r : Fits M F w n) (hG : Fit G) :
    Visit.test θ o' h.fit.one hw P.val (L.product θ h.fit.one hu (fun i => Slot.point θ (y i))) =
      c^Flow.count (P₀).2 * (J₀).value pole p.b p.L p.D G := by
  rw [Visit.test,Placement.Layout.product_point,Slot.pairing_point,F.put_slice,← he,p.reads,
    High.weight,stamp pole hz p L P hf y r hG]

include hf in
theorem measured {V : Flow.Family → ℝ} (hV : Steady F.cost F.period_pos o V)
    (ht : η.val ≤ θ.val) (r : Fits M F w n) (hG : Fit G) :
    Visit.test θ (F.put o θ.width (F.widen η.val θ.val v)) h.fit.one hw P.val
      (L.product θ h.fit.one hu (fun i => Slot.point θ (y i))) =
      c^Flow.count (P₀).2 * (J₀).value pole p.b p.L p.D G :=
  point pole hz p L P hf y hu hw (F.value_put hV η θ ht v) r hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
