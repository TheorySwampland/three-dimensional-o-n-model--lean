module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.MeasuredSigned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.MeasuredTranslate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Invariant

/-! Obtain cubic equivariance of the actual balanced root from measurements along one punctured arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Filter
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Calibration.Symmetry
open Calibration.Parent.Seed.Kernel (PairInvariant)
open Turn.Rigid
open Scaling.Selection.Letter.Period.Magnetic.Initial
open scoped Classical Topology

set_option maxHeartbeats 2000000

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {u r K b : ℝ} {θ : Wide} {W : Values}
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)

variable {e s v} {hK : 0 ≤ K} {hc : 1 ≤ c} {M : Transfer.RealArc.Rates} {m₁ : ℝ}

theorem measured_invariant (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u) (hb : Transfer.Bulk.Size G u r b)
    (hw : η.val < θ.val) (v₀ : ℝ) (hδ : u+v₀ ≤ r)
    (hS : Intrinsic.Sample e T 0 (𝓝[≠] 0))
    (h₉ : ∀ᶠ τ in 𝓝[≠] (0:ℝ),
      let Q := Contact.raw F o η x τ
      Place.Invariant F Q ∧ Cube.Preserves F Q ∧
      Turn.Column.uniform G (Transfer.RealArc.column e s v τ) ∧
      PairInvariant G (Transfer.RealArc.matrix e s τ) ∧
      Near s.motor Q ∧ Far s.motor Q ∧
      Turn.Integral.Sphere.Respects T s.density Q ∧
      Turn.Integral.Seam.Sides s.motor Q ∧
      ∀ j, PairInvariant F (fun p => s.motor.linkRow.form Q (p,j))) (H : ℝ) :
    Turn.Seed.Invariant (balancedRoot A h hs hb hw v₀ H) := by
  refine balanced_invariant A h hs hb hw v₀
    (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) from tendsto_id) hδ ?_
    (measured_signed e s v h hs hb v₀ hc hS h₉) H
  refine measured_translates e s v h hs hb v₀ hS ?_
  filter_upwards [h₉] with τ hτ
  obtain ⟨hi,_,_,_,_,_,_,hsides,_⟩ := hτ
  exact ⟨hi,hsides⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
