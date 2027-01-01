module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Series

/-! With a decoupled exterior test, the paired reading follows directly from the geometric bounds and the two support counters. -/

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

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

variable {T : Reading W} (sites : W → Finset Site)

open Real (exp)
open UniqueCFT.Report (Law)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {δ C c₀ B₀ : ℝ} {g : (I → Z) → ℝ}
    {E : Record F W a η B₀ X}

theorem actual_read (hs : Measurable sites) (hv : ∀ w, sites w ⊆ X)
    (hd : D.closed) (hT : D.Scaled T) (hp : D.Velocity T)
    (h : E.Decoupled T c₀ μ Q g) (hq : Base μ Q q δ) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (he : E.used = D.used)
    (hu : ∀ l, x l ∈ grade D.used (n+l))
    (ho : ∀ i, (D.operation i).Local (grade (fun w => (sites w).card)))
    (hsites : ∀ l, x l ∈ grade (fun w => (sites w).card) l)
    (hC : 1 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i))
    (hc : exp (2*charge B₀ δ a η*|t|) ≤ 3/2)
    (hδ : δ⁻¹*D.majorant C*|t| ≤ 1/2)
    {z : ℂ} (hz : HasSum (fun n => (D.evaluate T n 0 0
      (D.physical x t n n 0 0) : ℂ)) z) :
    D.Restored x sites hs T t z :=
  D.restore_all x sites hs T t hv hd hT hp
    (fun Y _ => D.recovered_sum x t sites hs h hq hg he hu ho hsites hC hx hc hδ Y) hz

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
