module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Receipt

/-! Use an actual forward signal at the lower interval and spend the rest of the width on the reverse and its exact occupancy counter. -/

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

include d h hd ht hz hc in
theorem narrow_account {E : Record F V η θ B₀ Z.zone} {π : W → V}
    (hp : D₀.Forgets E π) {R : Reading V}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)
    (hv : ∀ v, sites v ⊆ Z.zone)
    (hE : (E.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hm : ∀ n, ((D₀.tighten (ha.trans hab) hb).operation n).Local
      (grade (fun x => (sites x).card)))
    (he : ∀ i, (D₀.tighten (ha.trans hab) hb).activation
      (atoms Z 1 U (spread Z P) t) sites hs₀ ∅ i = if i = 0 then vacuum b w else 0)
    (hsmall : exp (2*charge B δ₀ a b*|t|) ≤ 3/2)
    (hcost : δ₀⁻¹*((D₀.tighten (ha.trans hab) hb).majorant (exp θ.val*seedCost C K)^2)*|t| ≤ 1/2) :
    (D₀.tighten (ha.trans hab) hb).Account (atoms Z 1 U (spread Z P) t) sites hs₀ (hp.pull R) t := by
  have hh : (D₀.tighten ha (hab.trans hb)).Forgets (E.tighten ha (hab.trans hb)) π :=
    ⟨hp.measurable,hp.graph,hp.used,hp.run⟩
  have hh' := hh.decoupled hE
  have hu : Presented Z P (D₀.tighten (ha.trans hab) hb) sites U C w :=
    ⟨h.cost,h.support,h.grade,h.empty⟩
  exact actual_account (hp.pull R) (d.tighten (ha.trans hab) hb) hu hs₀
    (narrower hd (ha.trans hab) hb) hm ht hz hc hv
    (hh'.scaled.portion hab.le hb le_rfl) (hh'.velocity.portion hab.le hb le_rfl)
    (hh'.front hab hb.le) hq hg rfl he hsmall hcost

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
