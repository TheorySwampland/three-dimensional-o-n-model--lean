module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Event

/-! The disjoint pinned and activated positions share the hidden field and use independent private readings given that field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}
open MeasureTheory
open Shield.Frontier.Letter.Activation.Record (marginal)
variable [Fintype A] [MeasurableSingletonClass A] {Y : Finset Site}

variable {Ω : Type} [MeasurableSpace Ω] (P : Sensor Ω A) (μ : ProbabilityMeasure Ω)

theorem marginal_pair (hb : T.base = P.draw μ)
    (hM : M ⊆ T.zone) (p : ↥M → A) (hy : Y ⊆ T.zone \ M) (w : ↥Y → A) :
    Shield.Frontier.Letter.Activation.Record.marginal T (pin T M p) Y w =
      ∫ ω, (∏ i : ↥Y, (P.read ω i.val).mass (w i)) *
        ∏ i : ↥M, (P.read ω i.val).mass (p i) ∂μ.toMeasure := by
  have hd : Disjoint Y M := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hy hi)).2
  rw [marginal_event T hM p (hy.trans sdiff_subset),hb,
    Joining.pair P μ (event_reads Y w) (event_reads M p) hd]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Joining.value,event_mean,sample_entries]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
