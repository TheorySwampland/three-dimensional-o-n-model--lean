module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the last wrapped reading at its true source sphere. Its remaining inverse cube combines with the mark gain to give an inverse sixth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Network.Flow.Mark.Book (sphere)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {q s : Flow.Sphere} {w : Flow.Family} {y : Point 2} {L R : ℝ} {n : ℕ}

set_option maxHeartbeats 850000

open Acceleration.Start.Transfer (amount)
variable {J : Type} [CommRing J] [Algebra ℝ J] {G : Frame κ} {η : Wide}
    {c C : ℝ} {I : Flow.Family → Point 2 → J} (μ : Module.Dual ℝ J)

local notation "M₀" => margin F T R * F.ratio.val
local notation "v₀" => Network.Flow.Frame.wrap ((w,q),n)
local notation "s₀" => F.around T.fine v₀ y

theorem Level.reciprocal (h : Level F T R q y n) (hq : q.1 = 0)
    (hr : (Room.top F.ratio q n).2.val ≤ s.2.val) :
    (s.2.val^3)⁻¹ ≤ M₀^3 * (QFTInfra.Foundation.radius y)⁻¹^3 := by
  have hu := h.upper
  have hl := h.lower
  rw [hq,sub_zero] at hu hl
  have hp := (mul_pos (margin_pos ..) (Room.top F.ratio q n).2.property).trans_le hl
  rw [← inv_pow,← mul_pow]
  refine pow_le_pow_left₀ (inv_pos.mpr s.2.property).le ?_ 3
  rw [← div_eq_mul_inv,le_div_iff₀ hp,inv_mul_eq_div,div_le_iff₀ s.2.property]
  exact hu.trans (mul_le_mul_of_nonneg_left hr
    (mul_pos (margin_pos ..) F.ratio.property).le)

def lastCost (F G : Frame κ) (T : Tuning κ) (η : Wide) (C R : ℝ) :=
  C * sourceFee F G η (2 * (margin F T R * F.ratio.val)) *
    (margin F T R * F.ratio.val)^6

theorem lastCost_nonneg (F G : Frame κ) (T : Tuning κ) (η : Wide) (hC : 0 ≤ C) (R : ℝ) :
    0 ≤ lastCost F G T η C R :=
  mul_nonneg (mul_nonneg hC (sourceFee_pos ..).le) (by positivity)

theorem wrapped_bound (hr : G.ratio.val = F.ratio.val) (hf : Fit F) (hc : 1 ≤ c)
    (hη : η.val ≤ 1/2) (hC : 0 ≤ C)
    (hI : ∀ v z, Proper F v → Avoids F T v z →
      Acceleration.Start.Transfer.amount c v * |μ (I v z)| ≤ ((F.around T.fine v z).2.val^3)⁻¹ *
        (C * paddedPrice G η v (F.around T.fine v z)))
    (he : Enclosure F w q) (hne : w.1 ≠ 0) (hq : q.1 = 0) (hy : Level F T R q y n) :
    Acceleration.Start.Transfer.amount c w * |μ (I v₀ y)| ≤ lastCost F G T η C R *
      (paddedPrice G η w q * q.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6) := by
  have hn : v₀.1 ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hne) _)
  have hv := he.local_at hf n
  have hs := source_cluster hf hv hy.twice hy.upper hn hy.large
  have hd := source_price hr hη w q n hs
  have hl := hy.reciprocal (s := s₀) hq (by
    have hu := hs.first (⟨0,Nat.zero_lt_one⟩ : Fin (seed s₀).1)
    rw [one_mul] at hu
    exact hu)
  have hu := hI v₀ y (he.wrap n) (distant_avoids hf hv hy.twice T)
  have hp := padded_pos G η v₀ s₀
  have htop := padded_pos G η w q
  have hM := mul_pos (margin_pos F T R) F.ratio.property
  have hfee := sourceFee_pos F G η (2*M₀)
  have hpos : 0 < QFTInfra.Foundation.radius y := by
    have ht := hy.lower
    rw [hq, sub_zero] at ht
    exact (mul_pos (margin_pos ..) (Room.top F.ratio q n).2.property).trans_le ht
  refine (mul_le_mul_of_nonneg_right (amount_le_join hc w (ring q n)) (abs_nonneg _)).trans ?_
  refine hu.trans ((mul_le_mul hl (mul_le_mul_of_nonneg_left hd hC)
    (mul_nonneg hC hp.le) (by positivity)).trans ?_)
  calc
    _ = C * sourceFee F G η (2*M₀) * paddedPrice G η w q * M₀^3 *
        (layerRate F.ratio.val^n * (QFTInfra.Foundation.radius y)⁻¹^3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hy.remainder hq)
      (by positivity)).trans_eq (by rw [lastCost]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
