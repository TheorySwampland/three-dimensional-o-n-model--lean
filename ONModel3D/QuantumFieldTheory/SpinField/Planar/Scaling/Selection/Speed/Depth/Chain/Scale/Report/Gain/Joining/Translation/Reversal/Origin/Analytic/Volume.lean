module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Enclosing all active sites in one ball charges one exponential per site of the active box. The logarithm of the box diameter does not multiply the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (exp)
open Shield.Frontier.Letter.Activation.Record.Duhamel (coverRadius radius_two upper_ball)
open Shield.Frontier.Letter.Activation.Route.Trace (enlarge)
open Joining.Translation.Interior.Exterior (ratios padded_gap paddedPrice)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide} {m : ℕ}

set_option maxHeartbeats 1300000

open Shield.Frontier.Letter.Activation.Record.Duhamel (in_ball)
open Acceleration.Start (cost_nonneg)

def baseCharge (F G : Frame κ) (η : Wide) (r : ℝ) :=
  exp (η.val * (1 + gapRate G.ratio.val * (spanFactor F r ^ 3 * unitVolume)))

theorem baseCharge_one (hf : 2 ≤ F.protect) (G : Frame κ) (η : Wide) (r : ℝ) :
    1 ≤ baseCharge F G η r := by
  have ht := spanFactor_pos hf r
  have hg := gapRate_pos G.ratio.val
  have hv := unitVolume_pos
  exact Real.one_le_exp_iff.mpr (mul_nonneg η.nonneg (by positivity))

theorem sphere_volume (hq : q.2.val ≤ spanFactor F r * (2*(m:ℝ)+1)) :
    q.2.val^3 ≤ spanFactor F r ^ 3 * (box m).card := by
  refine (pow_le_pow_left₀ q.2.property.le hq 3).trans_eq ?_
  rw [box_card,mul_pow]
  push_cast
  rfl

theorem box_charge (hf : 2 ≤ F.protect) (he : 1 ≤ G.protect) (hu : u ≤ 1)
    (hX : X ⊆ box m) (z : Fiber G u r X) (h : Enclosure F z.val q)
    (hr : G.ratio.val = F.ratio.val) (hq₀ : coverRadius r m ≤ q.2.val)
    (hq : q.2.val ≤ spanFactor F r * (2*(m:ℝ)+1)) :
    Network.Flow.expense G.ratio.val (pad z.val q).2 ≤ Slot.size G z.val +
      (box m).card * (1 + gapRate G.ratio.val * (spanFactor F r ^ 3 * unitVolume)) := by
  have hm (i : Fin z.val.1) : 2 * ‖(z.val.2 i).center‖ ≤ q.2.val := by
    refine le_trans ?_ hq₀
    have hi : ‖(z.val.2 i).center‖ ≤ 1 + |r| * m := in_ball he hu (enlarge hX z) i
    unfold coverRadius
    linarith only [hi,abs_nonneg r,Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (abs_nonneg r) (Nat.cast_nonneg m)]
  have hg : gaps (pad z.val q).2 (breadth F.ratio.val (pad z.val q).2) ≤
      gaps z.val.2 2 + spanFactor F r ^ 3 * (box m).card * unitVolume :=
    (padded_gap hf h).trans ((upper_ball (fun i => (z.val.2 i).first_pos)
      ((radius_two ..).trans hq₀) hm).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (sphere_volume hq) unitVolume_pos.le)))
  rw [← hr] at hg
  have hn : (1:ℝ) ≤ (box m).card := by
    exact_mod_cast (show 1 ≤ (box m).card from card_pos.mpr
      ⟨0,Critical.mem_box_norm.mpr (by simp)⟩)
  have hc : Fintype.card (Fin (pad z.val q).1) = z.val.1+1 := by rw [Fintype.card_fin,pad_size]
  rw [Network.Flow.expense,hc,count_pad,Slot.size,Nat.cast_add,Nat.cast_one]
  linarith only [hn,mul_le_mul_of_nonneg_left hg (gapRate_pos G.ratio.val).le]

theorem box_price (hf : 2 ≤ F.protect) (he : 1 ≤ G.protect) (hu : u ≤ 1)
    (hX : X ⊆ box m) (z : Fiber G u r X) (h : Enclosure F z.val q)
    (hr : G.ratio.val = F.ratio.val) (hq₀ : coverRadius r m ≤ q.2.val)
    (hq : q.2.val ≤ spanFactor F r * (2*(m:ℝ)+1)) (ha : η.val ≤ a.val) :
    paddedPrice G η z.val q ≤ (baseCharge F G η r)^(box m).card *
      Slot.price G a.val z.val := by
  rw [baseCharge,← Real.exp_natCast_mul]
  have ht : η.val * Network.Flow.expense G.ratio.val (pad z.val q).2 ≤
      a.val * Slot.size G z.val + (box m).card *
        (η.val * (1 + gapRate G.ratio.val * (spanFactor F r ^ 3 * unitVolume))) := by
    refine (mul_le_mul_of_nonneg_left (box_charge hf he hu hX z h hr hq₀ hq)
      η.nonneg).trans ?_
    rw [mul_add,mul_left_comm η.val ((box m).card:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (cost_nonneg _ _)) le_rfl
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht)
    (Slot.price_pos G 0 z.val).le).trans_eq ?_
  rw [Real.exp_add,Slot.price,Slot.price,zero_mul,Real.exp_zero]
  ring

theorem box_weight (hf : 2 ≤ F.protect) (he : 1 ≤ G.protect) (hu : u ≤ 1)
    (hX : X ⊆ box m) (z : Fiber G u r X) (h : Enclosure F z.val q)
    (hr : G.ratio.val = F.ratio.val) (hq₀ : coverRadius r m ≤ q.2.val)
    (hq : q.2.val ≤ spanFactor F r * (2*(m:ℝ)+1)) (ha : η.val ≤ a.val) :
    paddedPrice G η z.val q * q.2.val^3 ≤
      spanFactor F r ^ 3 * (2 * baseCharge F G η r)^(box m).card * Slot.price G a.val z.val := by
  have hp := spanFactor_pos hf r
  have hb := baseCharge_one hf G η r
  have hw := Slot.price_pos G a.val z.val
  have hc : ((box m).card:ℝ) ≤ (2:ℝ)^(box m).card := by
    refine (Nat.cast_le.mpr (Nat.le_succ _)).trans (Start.geometric_count _)
  have hv := (sphere_volume hq).trans (mul_le_mul_of_nonneg_left hc (pow_pos hp 3).le)
  refine (mul_le_mul (box_price hf he hu hX z h hr hq₀ hq ha) hv
    (pow_pos q.2.property 3).le (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
