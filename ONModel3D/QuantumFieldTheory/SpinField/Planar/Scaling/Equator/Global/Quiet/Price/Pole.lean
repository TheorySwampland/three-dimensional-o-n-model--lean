module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Pole.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Measurement
import UniqueCFT.Entropy.Loop.Column.Mutual
import Mathlib.Tactic.Linarith

/-! The two separated mutual informations at the pole are nonnegative.
After rotating both long sectors together the only possible loss is
the conditional information across a two-component annular base. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price

open Set Metric Real
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open ArcLoop (Gap long₁ long₂ actual)
open Arm.Slot (charge charge_symm)

variable {S : Finset Sweep.Site → ℝ} {M R r : ℝ}

namespace Pole

theorem lower (hs : StripEntropy S M) (h : Gap (R+r) r) :
    -charge S (long₂ (R+r) r \ long₁ (R+r) r)
      (long₁ (R+r) r ∩ long₂ (R+r) r) (long₁ (R+r) r \ long₂ (R+r) r) ≤
      Loop.Ratio.pole S R r := by
  have hR : 0 < R := by linarith only [h.pos,h.margin]
  have hu := window_loopQuarter R r 1
  have hv := window_loopQuarter R r (-1)
  have hm : 0 ≤ mutualInfo (planeReading S) (loopQuarter R r 1) (loopQuarter R r (-1)) := by
    rw [mutualInfo,planeReading_eq hu,planeReading_eq hv,planeReading_eq (hu.union hv)]
    exact Column.mutual_nonneg hs.submod hs.nonneg hu hv
  have he : 0 ≤ mutualInfo (planeReading S) (closedBall 0 R) (ball 0 (R+2*r))ᶜ := by
    rw [planeReading_ring hs.site hR h.pos]
    exact hs.exterior_nonneg (window_ball _ _) (window_ball _ _)
      (ball_subset_ball (by linarith only [h.pos]))
  have h₁ : Sweep.Window (long₁ (R+r) r) := ArcLoop.window ..
  have h₂ : Sweep.Window (long₂ (R+r) r) := ArcLoop.window ..
  have hc : conditional (actual S h).S ((actual S h).U ∪ (actual S h).V)
      (actual S h).gap₁ (actual S h).gap₂ =
      charge S (long₂ (R+r) r \ long₁ (R+r) r)
        (long₁ (R+r) r ∩ long₂ (R+r) r) (long₁ (R+r) r \ long₂ (R+r) r) := by
    change conditional (planeReading S) (loopQuarter R r 1 ∪ loopQuarter R r (-1)) _ _ = _
    rw [h.base,charge_symm]
    exact Loop.Lattice.info_eq S (h₁.inter h₂) (h₁.sdiff h₂) (h₂.sdiff h₁)
  rw [Loop.Ratio.pole_eq hs.site h,LoopEntropy.contact,hc]
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_left (add_nonneg hm he)

end Pole

theorem pole (hs : StripEntropy S M) :
    ∃ δ ∈ Ioc (0:ℝ) (1/8), ∀ R r : ℝ, 0 < r → r < R → R < 2*r →
      ∃ A B T, Shape R r δ True A B T ∧ -charge S A B T ≤ Loop.Ratio.pole S R r := by
  refine ⟨1/8,by norm_num,fun R r hr hR hu => ?_⟩
  refine ⟨_,_,_,Pole.shape hs.translate hr hR.le hu.le,?_⟩
  have h₁ : Sweep.Window (long₁ (R+r) r) := ArcLoop.window ..
  have h₂ : Sweep.Window (long₂ (R+r) r) := ArcLoop.window ..
  rw [← Contact.rotated (Pole.pull hs.translate) (h₂.sdiff h₁) (h₁.inter h₂) (h₁.sdiff h₂)]
  exact Pole.lower hs ⟨hr,by linarith only [hr,hR]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price
end
