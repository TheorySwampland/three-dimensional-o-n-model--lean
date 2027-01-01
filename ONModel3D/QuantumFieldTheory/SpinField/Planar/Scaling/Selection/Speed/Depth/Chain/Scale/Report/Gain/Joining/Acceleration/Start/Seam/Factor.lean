module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Plain

/-! A padded interior has the same number of marks and the same height as the bare interior. The change from height to marks costs only the chosen increase in the price of one item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Calibration.High

theorem height_pad (w : Flow.Family) (s : Flow.Sphere) :
    Grade.total (pad w s) = Grade.total w := by
  have hz : Grade.total (seed s) = 0 := Finset.sum_eq_zero fun _ _ => rfl
  change Grade.total (Flow.join w (seed s)) = _
  rw [Grade.total_join,hz,add_zero]

theorem price_factor {G : Frame κ} (h₁ : G.ratio = F.ratio) (h₂ : G.cost = c * F.cost)
    (hc : 1 ≤ c) (a : Wide) (w : Flow.Family) :
    Transfer.price G true a w * Reprice.scalar c w * c^Grade.total w =
      Transfer.amount c w * Transfer.price F true a w := by
  change ((G.cost^w.1 * markPrice G.ratio.val ^ count w.2) *
    Real.exp (a.val * expense G.ratio.val w.2)) * _ * _ =
    c^count w.2 * (F.cost^w.1 * markPrice F.ratio.val ^ count w.2 *
      Real.exp (a.val * expense F.ratio.val w.2))
  rw [h₁,h₂,mul_pow]
  have he : c^w.1 * Reprice.scalar c w * c^Grade.total w = c^count w.2 := by
    rw [Reprice.identity hc,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_pos (one_pos.trans_le hc) _).ne',
      mul_one]
  linear_combination F.cost^w.1 * markPrice F.ratio.val ^ count w.2 *
    Real.exp (a.val * expense F.ratio.val w.2) * he

theorem amount_cap (b : Pair F) (p : Root) (c : ℝ) :
    Transfer.amount c (padded F p) = Transfer.amount c (inner F b p) := by
  rw [Transfer.amount,Transfer.amount,padded,inner,Motor.capped,count_pad,count_join,
    Pattern.count_at,add_zero]

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
