module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Raw

/-! The bounded table actually evaluated by the tensor has the registered spherical value after restoring all point prices. -/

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
variable {o' : F.Tables} (he : Flow.value F.cost F.period_pos (F.put o η.width v) η.width =
    Flow.value F.cost F.period_pos o' θ.width)
local notation "T₀" => table L P θ o' h.fit.one hu hw
local notation "A₀" => (∏ i, Slot.price F θ.val (Subtype.val (y i)))
local notation "R₀" => read x (E.value b M (J₀))

include hxs hx hb hL hD hf he hG r in
theorem restored :
    (A₀) * T₀ y = c^Flow.count (P₀).2 * R₀ :=
  (at_points L P θ o' h.fit.one hu hw y).trans
    (raw pole hz p L P hf y hu hw E q hxs hx hb hL hD r hG he)

include hxs hx hb hL hD hf he hG r in
theorem unique (T : Table.Map (Fin j → Slot.Local F u))
    (hT : ∀ y : Fin j → Slot.Local F u, (∏ i, Slot.price F θ.val (y i).val) * T y =
      c^Flow.count (Flow.join P.val (L.assemble y).val).2 *
        read x (E.value b M (Graph.single pole hz (Flow.join P.val (L.assemble y).val)))) :
    T = T₀ := by
  refine Table.ext fun y => mul_left_cancel₀
    (Finset.prod_pos (s := Finset.univ) fun i _ => Slot.price_pos F θ.val (y i).val).ne' ?_
  exact (hT y).trans (restored pole hz p L P hf y hu hw E q hxs hx hb hL hD r hG he).symm

include hxs hx hb hL hD hf he hG r in
theorem evaluate {Λ : Type} [Fintype Λ] (U : Λ → Fin j → Slot.Mass F u) (f : Λ → ℝ) :
    ∃ T : Table.Map (Fin j → Slot.Local F u),
      (∀ y : Fin j → Slot.Local F u, (∏ i, Slot.price F θ.val (y i).val) * T y =
        c^Flow.count (Flow.join P.val (L.assemble y).val).2 *
          read x (E.value b M (Graph.single pole hz (Flow.join P.val (L.assemble y).val)))) ∧
      (∑ i, f i * Visit.test θ o' h.fit.one hw P.val (L.product θ h.fit.one hu (U i))) =
        ∑ i, f i * N.eval _ (N.tensor _ j (U i)) T :=
  ⟨T₀,fun y => restored pole hz p L P hf y hu hw E q hxs hx hb hL hD r hG he,
    sum L P θ o' h.fit.one hu hw U f⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
