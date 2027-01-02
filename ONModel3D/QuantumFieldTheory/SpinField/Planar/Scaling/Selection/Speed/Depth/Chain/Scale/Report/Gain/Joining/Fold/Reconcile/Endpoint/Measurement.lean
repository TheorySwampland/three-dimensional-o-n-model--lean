module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.System

/-! Every terminal report is taken on the original finite field, at the true cut index. Observations of a template are products of these single reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} {b : Book κ} {F : Frame κ}

open Critical Reference
open Relay.Layout (level mark Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)

variable {A : Type} [Fintype A] {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

local notation "W" => Relay.Layout.domain m j
local notation "v" => Relay.Layout.level F.ratio r i

def measured (i : ℕ) (y : Point 2) (c : Fin 2) : (↥W → A) → Direction :=
  if he : i ≤ n ∧ radius y ≤ 4 then
    report (((h.plan.zone i he.1).foot he.2).sample h.interior) (f i (mark p b.unit (Relay.Layout.level F.ratio r i) y c))
  else 0

theorem measured_at (hi : i ≤ n) (y : Point 2) (hy : radius y ≤ 4) (c : Fin 2) :
    measured h f i y c =
      report (((h.plan.zone i hi).foot hy).sample h.interior) (f i (mark p b.unit v y c)) := by
  rw [measured,dite_eq_left (And.intro hi hy)]

theorem family (hi : i ≤ n) (w : Word) (x : Fin w.length → Point 2)
    (hx : ∀ l, radius (x l) ≤ 4) {D : Set Site}
    (u : Entry.Family K j (Entry.cost N j) W D
      (Relay.Layout.array m N j p ρ b.unit v w x)) :
    (∏ l, measured h f i (x l) (w.label l)) =
      report u.read (Relay.Layout.batch p b.unit v (f i) w x) := by
  let T := fun l => Entry.sample K _ (u.item l).within
  let Y := fun l => f i (mark p b.unit v (x l) (w.label l))
  refine Eq.trans ?_ (report_independent T Y)
  refine prod_congr rfl fun l _ => ?_
  rw [measured_at h f hi _ (hx l)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint
end
