module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Account

/-! The same chart pays for every active set, with no loss in the radius from the size of the observation domain. -/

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

open Translation (Tilt Test)
open Translation.Vacuum (average)
open Translation.Attach (marked sheet)
open Reference (entries)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (Z : Tilt A) (P : ∀ Y : Finset Site, (↥Y → A) → N W)
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) {t : ℝ}

open Real (exp)
variable {U : Finset Site} {C : ℝ} {w : W}

open Route.Trace (restrict_atoms site_grade atoms_zero atoms_empty)
variable {Z P D₀ sites} {δ K : ℝ}
    (d : D₀.Crops sites w) (h : Presented Z P D₀ sites U C w)
    (hs₀ : Measurable sites)
    (hd : D₀.closed)
    (ho : ∀ n, (D₀.operation n).Local (grade (fun x => (sites x).card)))
    (ht : Z.Disk δ K) (hz : |t| < δ) (hc : 0 ≤ C)

open UniqueCFT.Report (Law)
variable {Ω I Z' V : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z'] [DecidableEq I]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z'}
    {q : Law (I → Z')} {δ₀ c₀ B₀ : ℝ} {g : (I → Z') → ℝ}

include d h hd ho ht hz hc in
theorem actual_account {E : Record F W a η B₀ Z.zone}
    (hv : ∀ v, sites v ⊆ Z.zone)
    (hT : D₀.Scaled T) (hp : D₀.Velocity T)
    (hE : E.Decoupled T c₀ μ Q g) (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hu : E.used = D₀.used)
    (he : ∀ i, D₀.activation (atoms Z 1 U (spread Z P) t) sites hs₀ ∅ i =
      if i = 0 then vacuum η w else 0)
    (hsmall : exp (2*charge B₀ δ₀ a η*|t|) ≤ 3/2)
    (hcost : δ₀⁻¹*(D₀.majorant (exp θ.val*seedCost C K)^2)*|t| ≤ 1/2) :
    D₀.Account (atoms Z 1 U (spread Z P) t) sites hs₀ T t :=
  D₀.account _ sites hs₀ T hv hd hT hp hE hq hg hu h.used ho (site_grade h.on_set)
    (sq_nonneg _) (Real.exp_pos _).le (uniform_price d h hs₀ hd ho ht hz hc he) hsmall hcost

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
