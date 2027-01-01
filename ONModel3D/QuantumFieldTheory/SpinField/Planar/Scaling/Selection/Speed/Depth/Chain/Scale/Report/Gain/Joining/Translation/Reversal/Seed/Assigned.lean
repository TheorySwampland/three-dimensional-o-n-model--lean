module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.FixedSupport

/-! Every activation is a finite sum of single-word responses on its own support. This identity still uses the original ambient operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}

variable [Fintype I] [DecidableEq I] [Fintype Z]
    {B K : ℝ} (P : Kernels I Z F u r T.zone η θ B C K)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (d : Crops (record P) tracked (Label.start z,∅,Acceleration.Support.unit F u r T.zone))

local notation "D₀" => Record.tighten (record P) ha hb

include d in
theorem assigned_activation (hu : U ⊆ T.zone) (hx : X ⊆ T.zone) (t : ℝ) (n : ℕ) :
    (D₀).activation (atoms T 1 U (spread T (b₀.source I z T.zone)) t)
      tracked measurable_tracked X n =
      ∑ Y ∈ (U ∩ X).powerset, ∑ w, wordCharge (wordSlope T t) Y w •
        (D₀).activation (singleRow b₀ I z T.zone Y w) tracked measurable_tracked X n := by
  have hr := Route.Trace.restrict_atoms (f := 1) (Y := X) (t := t)
    (source_presented b₀ I z T P hu).on_set
  have h₁ := ((d.tighten ha hb).scope X hx).same hr (narrower (Route.Trace.closed P) ha hb)
    ((d.tighten ha hb).closed _ _) measurable_tracked n
  rw [h₁,funext (atoms_local T b₀ I z (U := U ∩ X) (inter_subset_left.trans hu) t),split_row,
    inter_eq_left.mpr (inter_subset_right.trans hx)]
  change (D₀).activateLinear tracked measurable_tracked X n _ = _
  simp only [map_sum,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
