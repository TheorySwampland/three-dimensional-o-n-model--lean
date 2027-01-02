module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Coordinate
import Mathlib.Tactic.Positivity

/-! Sum the two finite table indices and all real jet coordinates before taking any radial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Joint.Density.Annulus (crown)
open Acceleration.Start.Transfer (amount)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J ι : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [Fintype ι]
    {F G : Frame κ} {W : Flow.Family → ℝ} {Z : Flow.Family → J}
    {c C : ℝ} {η : Wide} {w : Flow.Family} {q : Flow.Sphere} {n : ℕ}

set_option maxHeartbeats 1000000

def packetCost (ι : Type) [Fintype ι] (F G : Frame κ) (η : Wide) :=
  ∑ _ : κ, ∑ k : κ, ∑ _ : ι, crownCost F G η k

theorem packetCost_nonneg (ι : Type) [Fintype ι] (F G : Frame κ) (η : Wide) :
    0 ≤ packetCost ι F G η :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => crownCost_nonneg ..

variable (μ : Module.Dual ℝ J) {f : ι → Flow.Family → ℝ} {φ : ι → Module.Dual ℝ J}
    (hp : ∀ x z, μ (Z x * z) = ∑ l, f l x * φ l z)
    (hr : G.ratio.val = F.ratio.val) (hf : Fit F) (hc : 1 ≤ c)
    (hη : η.val ≤ 1/2) (hC : 0 ≤ C)
    (hf' : ∀ l x, Acceleration.Start.Transfer.amount c x * |f l x| ≤ C * load G.ratio.val G.cost η.val x)

include hp hr hf hc hη hC hf'

theorem pair_bound (w : Flow.Family) (q : Flow.Sphere) (n : ℕ)
    (D : Module.End J (κ → J)) (z : κ → J) {Y : ℝ}
    (hy : ∀ i k l, |φ l (z i * Book.entry D i k)| ≤ Y) :
    Acceleration.Start.Transfer.amount c w * |μ (∑ i, z i * D (crown F Z (w,q) n) i)| ≤
      packetCost ι F G η * (C * paddedPrice G η w q * layerRate F.ratio.val^n * Y) := by
  have ht : 0 ≤ Acceleration.Start.Transfer.amount c w := (pow_pos (zero_lt_one.trans_le hc) _).le
  have hl := layer_pos F.ratio.property
  have ho := padded_pos G η w q
  rw [map_sum,packetCost,sum_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [component μ hp D i,sum_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have he := crownCost_nonneg F G η k
  rw [abs_mul,← mul_assoc,← mul_assoc (crownCost F G η k)]
  exact mul_le_mul (crown_bound hr hf hc hη hC (hf' l) w q n k) (hy i k l)
    (abs_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
