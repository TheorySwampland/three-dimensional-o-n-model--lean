module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same coefficient rate, exponential volume factor and linear distance threshold for every active box and all its subgraphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow Network.Flow.Room
open Acceleration.Support (Fiber)
open QFTInfra.Foundation (Point)
open Real (exp)
open Shield.Frontier.Letter.Activation.Record.Far (norm_coordinate)
open Shield.Frontier.Letter.Activation.Record.Exterior.Response (Majorant)
open Joining.Translation.Interior.Exterior
  (paddedPrice initial_price entryCharge enclosure ratios)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {η a : Wide} {c R K B u r : ℝ}
    {T : Tuning κ} {X : Finset Site}

def ExteriorBound (F G : Frame κ) (η : Wide) (c R B : ℝ)
    (I : Flow.Family → Point 2 → ℝ) : Prop :=
  ∀ {w : Flow.Family} {q : Flow.Sphere}, Enclosure F w q → q.1 = 0 →
    ∀ y : Point 2, R * q.2.val ≤ QFTInfra.Foundation.radius y →
      Transfer.amount c w * |I w y| ≤
        B * (paddedPrice G η w q * q.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6)

theorem support_bound (hf : 2 ≤ F.protect) (hp : G.period = F.period)
    (hl : G.long = F.long) (he : G.protect = F.protect) (hu : u ≤ 1)
    (hη : η.val ≤ a.val) (hR : 0 < R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (T : Tuning κ) (c r : ℝ) :
    ∃ L Z H : ℝ, 0 < L ∧ 0 ≤ Z ∧ 1 ≤ H ∧ ∀ (m : ℕ) (X : Finset Site), X ⊆ box m →
      ∀ (n : ℕ) (I : Flow.Family → Point 2 → ℝ),
        ExteriorBound F G η c R (K^n * B) I →
        Majorant G u r X a c (L * (2*(m:ℝ)+1)) (Z * H^(box m).card * K^n)
          (fun w => Response.masked G T w (I w)) := by
  have hd := spanFactor_pos hf r
  have hh := baseCharge_one hf G η r
  refine ⟨R * spanFactor F r,B * spanFactor F r ^ 3,2 * baseCharge F G η r,
    mul_pos hR hd,by positivity,one_le_mul_of_one_le_of_one_le one_le_two hh,fun m X hX => ?_⟩
  obtain ⟨q,hq,hq',hs,hw⟩ := box_sphere hf hp hl he hu r m
  intro n I hi w y hy
  have ht := Slot.price_pos G a.val w.val
  simp only [Response.masked,Set.indicator_apply]
  split
  · rw [norm_coordinate] at hy
    rw [Real.norm_eq_abs,norm_coordinate]
    have hy' := (mul_le_mul_of_nonneg_left hs hR.le).trans ((mul_assoc ..).symm.le.trans hy)
    have hw' := box_weight hf (one_le_two.trans (hf.trans_eq he.symm)) hu hX w (hw X hX w)
      (ratios hp hl) hq' hs hη
    refine (hi (hw X hX w) hq _ hy').trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' (by positivity))
      (mul_nonneg (pow_nonneg hK _) hB)).trans_eq ?_
    ring
  rw [norm_zero,mul_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
