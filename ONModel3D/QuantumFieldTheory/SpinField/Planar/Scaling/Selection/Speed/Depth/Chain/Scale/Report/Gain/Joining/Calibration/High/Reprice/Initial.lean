module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Reslice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Build

/-! Equality on all words at one width determines the linear change
at every other width. Steadiness fixes the origin of each slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Filter
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Network.Diagram (Graph)

namespace Transport

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η μ θ : Wide} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Network.Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound)}
    {X : Supply κ Q Δ p d u η} (J : Transport z bound t X)
    {V : Flow.Family → ℝ}

local notation "O" => baseline F.period z.sound F.cost_pos bound

set_option maxHeartbeats 800000

theorem readAt (hv : Steady F.cost F.period_pos O V)
    (μ : Wide) (x : Table.Map F.Tone) :
    value X.F.cost X.F.period_pos (X.F.put X.o μ.width (J.move x)) μ.width =
      weight t.a (value F.cost F.period_pos (F.put O μ.width (t.down x)) μ.width) :=
  reslice hv X.stable J.period J.long J.protect (J.read x) μ

theorem initialAt (hv : Steady F.cost F.period_pos O V) (μ : Wide) :
    J.move (F.slice t.sheet μ.width) = X.F.slice X.o μ.width := by
  have he := J.read (F.slice t.sheet η.width)
  rw [J.initial,t.down_slice,X.F.put_slice,F.put_slice,X.stable η,hv η] at he
  apply put_injective X.F X.o μ
  dsimp only
  rw [J.readAt hv,t.down_slice,F.put_slice,X.F.put_slice,hv μ,X.stable μ]
  exact he.symm

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
