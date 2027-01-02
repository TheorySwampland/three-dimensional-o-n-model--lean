module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact mark discount absorbs the nine units of gap expense per external level. Half a unit of exponential decay remains after paying the third power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume)
open Acceleration.Support (Carrier Fiber omega_cover)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide}

set_option maxHeartbeats 950000

def layerRate (B : ℝ) := (B⁻¹)^3 * exp (-(1/2 : ℝ))

theorem layer_pos {B : ℝ} (hB : 0 < B) : 0 < layerRate B :=
  mul_pos (pow_pos (inv_pos.mpr hB) _) (Real.exp_pos _)

theorem layer_decay {B : ℝ} (hB : 0 < B) (hη : η.val ≤ 1/2) (n : ℕ) :
    markPrice B ^ n * exp (η.val * (n * 9)) ≤ layerRate B ^ n := by
  rw [markPrice,layerRate,mul_pow,mul_pow,mul_assoc,← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (pow_nonneg (pow_pos (inv_pos.mpr hB) _).le _)
  linarith only [mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg n)]

theorem layer_price {v : Flow.Family} {C D E : ℝ} {n : ℕ}
    (hr : G.ratio.val = F.ratio.val) (hη : η.val ≤ 1/2) (hc : 0 ≤ C)
    (hp : Slot.price G 0 v ≤ Slot.price G 0 w * (C * markPrice F.ratio.val^n))
    (hd : D ≤ expense F.ratio.val (pad w q).2 + (E + n*9)) :
    Slot.price G 0 v * exp (η.val * D) ≤
      paddedPrice G η w q * (C * exp (η.val * E)) * layerRate F.ratio.val^n := by
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd η.nonneg)
  rw [mul_add,mul_add,Real.exp_add,Real.exp_add] at hh
  have hs := Slot.price_pos G 0 w
  have hm := markPrice_pos F.ratio.property
  refine (mul_le_mul hp hh (Real.exp_pos _).le (by positivity)).trans ?_
  rw [paddedPrice,hr]
  refine le_trans (b := Slot.price G 0 w * exp (η.val * expense F.ratio.val (pad w q).2) *
      (C * exp (η.val * E)) * (markPrice F.ratio.val^n * exp (η.val * (n * 9))))
    (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (layer_decay F.ratio.property hη n) (by positivity)

theorem load_price (G : Frame κ) (η : Wide) (w : Flow.Family) :
    load G.ratio.val G.cost η.val w =
      Slot.price G 0 w * exp (η.val * expense G.ratio.val w.2) := by
  rw [load,Slot.price,zero_mul,Real.exp_zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
