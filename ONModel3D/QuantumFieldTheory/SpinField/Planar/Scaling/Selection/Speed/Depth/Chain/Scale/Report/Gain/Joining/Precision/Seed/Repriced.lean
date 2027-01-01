module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Correspondence

/-! A single marked arc induces an ordinary arc and an arc on the
repriced panel. Restricting the two arcs to a common wider slice
preserves the full word identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Critical Network Network.Flow Filter Acceleration
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Network.Diagram (Graph)

namespace Bare.Rooted

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η μ : Wide} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Network.Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound)}
    {X : Supply κ Q Δ p d u η} (J : Transport z bound t X)
    {x : ℝ → Table.Map F.Tone} {V : Flow.Family → ℝ}

local notation "O" => baseline F.period z.sound F.cost_pos bound

set_option maxHeartbeats 800000

theorem graded_curve (h₀ : x 0 = F.slice t.sheet η.width) (hx : AnalyticAt ℝ x 0) :
    Start.Local.Repricing F X.F t.a η O X.o (t.down ∘ x) (J.move ∘ x) := by
  refine ⟨one_pos.trans_le t.one,J.period,J.long,J.ends,?_,?_,
    (t.down.analyticAt _).comp hx,(J.move.analyticAt _).comp hx,fun r => J.read (x r)⟩
  · rw [Function.comp_apply,h₀,t.down_slice]
  rw [Function.comp_apply,h₀,J.initial]

theorem graded_widen (hv : Steady F.cost F.period_pos O V)
    (h₀ : x 0 = F.slice t.sheet η.width) (hx : AnalyticAt ℝ x 0)
    (he : η.val ≤ μ.val) (hμ : μ.val ≤ 1/10) :
    Start.Local.Repricing F (X.atWidth μ hμ).F t.a μ O (X.atWidth μ hμ).o
      (F.widen η.val μ.val ∘ (t.down ∘ x))
      (X.F.widen η.val μ.val ∘ (J.move ∘ x)) :=
  (graded_curve J h₀ hx).widen hv X.stable he

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
