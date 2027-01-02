module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Assembly

/-! The local kernel sees the position of its provisional sphere. Restrict it to a single activated site and a measurable region of that cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Acceleration.Start.Local (site site_measurable)
variable {T : Tuning κ} {b : ℝ} {η : Wide} {y : Network.Volume.Space}
    {S : Set Network.Volume.Space} {B : Kernel}

def gate (r : ℝ) (i : Site) (S : Set Network.Volume.Space) : Set Place :=
  {p | site r (WithLp.toLp 2 p.2.2.1) = i ∧ WithLp.toLp 2 p.2.2.1 ∈ S}

theorem measurable_gate (r : ℝ) (i : Site) (hS : MeasurableSet S) :
    MeasurableSet (gate r i S) := by
  have h : Measurable fun p : Place => WithLp.toLp 2 p.2.2.1 :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp measurable_snd.snd.fst
  exact (((site_measurable r).comp h) (measurableSet_singleton i)).inter (h hS)

theorem point_gate (F : Frame κ) (T : Tuning κ) (b r : ℝ) (a : Wide)
    (w : Flow.Family) (y : Network.Volume.Space) (i : Site) (S : Set Network.Volume.Space) :
    Bulk.point F T b a w y ∈ gate r i S ↔ site r y = i ∧ y ∈ S := Iff.rfl

def restrict (r : ℝ) (i : Site) (hS : MeasurableSet S) : Map Place Place :=
  mask (gate r i S) (measurable_gate r i hS)

theorem restrict_norm (hS : MeasurableSet S) : ‖restrict r i hS‖ ≤ 1 :=
  N.norm_pull_le ..

theorem restrict_normal (hS : MeasurableSet S) : Normal (restrict r i hS) :=
  mask_normal _ _

theorem restrict_value (hS : MeasurableSet S) (f : Table.Map Place) :
    restrict r i hS f (Bulk.point F T b a w y) =
      if site r y = i ∧ y ∈ S then f (Bulk.point F T b a w y) else 0 := by
  change (gate r i S).indicator (1 : Place → ℝ) (Bulk.point F T b a w y) *
    f (Bulk.point F T b a w y) = _
  simp only [Set.indicator,point_gate,Pi.one_apply,ite_mul,one_mul,zero_mul]

theorem Law.add {C : Kernel} (h : Law F T u r b η θ B) (g : Law F T u r b η θ C) :
    Law F T u r b η θ (B+C) := by
  refine ⟨h.normal.add g.normal,?_⟩
  intro w X y hw hy a a' ha ha' hh f f' he
  change _ * (B f _ + C f _) = _ * (B f' _ + C f' _)
  rw [mul_add,mul_add,h.agree hw hy ha ha' hh f f' he,g.agree hw hy ha ha' hh f f' he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
