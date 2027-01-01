module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width

/-! Reuse the identical linear map on positive widths. The input need
not be a relaxation of any bounded input at width zero. -/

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

def atWidth (hv : Steady F.cost F.period_pos O V) (μ : Wide) (hμ : μ.val ≤ 1/10) :
    Transport z bound t (X.atWidth μ hμ) where
  move := J.move
  initial := J.initialAt hv μ
  read := J.readAt hv μ
  period := J.period
  long := J.long
  protect := J.protect
  ends := J.ends
  price := J.price

theorem move_widen (hv : Steady F.cost F.period_pos O V) (h : μ.val ≤ θ.val)
    (x : Table.Map F.Tone) :
    J.move (F.widen μ.val θ.val x) = X.F.widen μ.val θ.val (J.move x) := by
  apply put_injective X.F X.o θ
  dsimp only
  rw [J.readAt hv θ,t.down_widen h,← F.value_put hv μ θ h,
    ← X.F.value_put X.stable μ θ h,J.readAt hv μ]

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
