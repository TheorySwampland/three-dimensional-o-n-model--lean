module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Restricted

/-! The first derivative of a normalized local observation tends to zero when its exterior is integrable and its signed spherical readings remain bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (δ : ℝ)
    (hE : MeasurableSet E)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ hE X
set_option maxHeartbeats 1500000

open RealArc (column matrix sampled shrink)
open Acceleration.Start.Local (region)

namespace Far

variable {R : Finset Site} {A₀ J₀ : Type} [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source G u r θ J₀)
    (U : Site → A₀ → Acceleration.Support.Space G (r/2) r {0}) (p : ↥R → A₀)
    (ha : η.val < a.val) (ha' : a.val < θ.val)

local notation "D₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ
local notation "J" => Bulk.display G T b r Set.univ (V₀ 0) (fun _ => V₀ 0)
  (column e S v 0) (matrix e S 0) (sampled (shrink S) η x 0)


include ha in
theorem slope_limit (he : G.protect = F.protect) {B K' : ℝ}
    (hB : 0 ≤ B) (hK' : 0 ≤ K')
    (h₀ : ∀ Q : Sphere, Q.1 = 0 → ∀ w : Fiber G (r/2) r R,
      Enclosure F w.val Q →
      IntegrableOn (J w.val) (outer (cutoff F T Q)) ∧
      ‖∫ z in outer (cutoff F T Q), J w.val z‖ ≤
        B * Slot.price G a.val w.val / Transfer.amount c w.val ∧
      ∀ᵐ z ∂volume.restrict (outer (cutoff F T Q)),
        ‖J w.val z‖ ≤ K' * Slot.price G a.val w.val / Transfer.amount c w.val * (‖z‖⁻¹)^3)
    (hd : ∀ᶠ n in atTop, ∀ hR : R ⊆ box n, ∀ w : Fiber G (r/2) r R,
      Seam.Full.response e S v b Set.univ 0 a (place L hR w) (fun _ => V₀ 0) -
        deriv (fun t => V₀ t w.val) 0 = -(∫ z in (region r (box n))ᶜ, J w.val z)) :

    Tendsto (slope A h hs hb hw δ hf hu L U p a ha') atTop (𝓝 0) := by
  have hf' : 0 < F.protect := he ▸ (one_pos.trans_le hf)
  refine flux_average (T := T) (f := J) L U p ha' hf' he e.period e.long
    (one_pos.trans_le hc) hB hK' ?_ ?_
  · intro Q hQ w hw'
    unfold exteriorPrice
    simpa only [← mul_div_assoc] using h₀ Q hQ w hw'
  filter_upwards [hd] with n hn hR w
  exact charged_box A h hs hb hw δ hf hu L ha ha' hR w (hn hR w)

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
