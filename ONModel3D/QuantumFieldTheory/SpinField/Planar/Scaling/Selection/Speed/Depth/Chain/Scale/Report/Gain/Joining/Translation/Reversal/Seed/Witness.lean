module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Vacant

/-! The physical chart gives the expansion of the actual initial word table, with a single price for arbitrary occupancy and derivative orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open UniqueCFT.Report (Law)
variable {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t : ℝ} {U : Finset Site}

variable {L δ δ₀ c₀ : ℝ} {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

include d in
theorem graph_account
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hu : U ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hz : |t| < δ)
    (hsmall : exp (2*charge (B+K) δ₀ a b*|t|) ≤ 3/2)
    (hcost : δ₀⁻¹*(((record P).tighten (ha.trans hab) hb).majorant
      (exp θ.val*seedCost (∑ i, ‖b₀.column i‖) L)^2)*|t| ≤ 1/2) :
    ((record P).tighten (ha.trans hab) hb).Account
      (atoms Z₀ 1 U (spread Z₀ (b₀.source I z Z₀.zone)) t) tracked measurable_tracked
      (signal Z₀ R) t := by
  have hf := tracks Z₀ P G h
  have hc : 0 ≤ ∑ i, ‖b₀.column i‖ := sum_nonneg fun _ _ => norm_nonneg _
  exact narrow_account (R := R) d (source_presented b₀ I z Z₀ P hu) measurable_tracked
    (Route.Trace.closed P) ht hz hc hf ha hab hb (fun _ => inter_subset_right)
    hE hq hg (narrow_tracked Z₀ P _ _) (inactive Z₀ b₀ z P d _ _ hu t) hsmall hcost

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
