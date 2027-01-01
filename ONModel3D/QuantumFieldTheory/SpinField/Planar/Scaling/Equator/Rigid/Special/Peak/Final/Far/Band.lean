module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the sparse source only beyond a moving inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H K L M N P R T U a b d k p q s u v w ε : ℝ}

theorem offset (hh : 0 ≤ H) (hM : H * 2^(17/4:ℝ) ≤ R^(1/4:ℝ))
    (hf : Band.Thin H f) (hR : 1 ≤ R) {x : Point 2} (hx : R/2 ≤ 1+‖x‖) :
    f x ≤ R^(-(4:ℝ)) := by
  have hp := zero_lt_one.trans_le hR
  have hs := rpow_le_rpow_of_nonpos (half_pos hp) hx (by norm_num : -(17/4:ℝ) ≤ 0)
  refine (hf x).trans ((mul_le_mul_of_nonneg_left hs hh).trans ?_)
  rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    neg_neg,mul_comm (R^(-(17/4:ℝ))),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq ?_
  rw [← rpow_add hp]
  norm_num

theorem band (h : Band.Allow F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hb : 1 ≤ B) (hf : PositiveSource f B) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (hg : PositiveSource g B) (hk : 1 ≤ k) (hur : u ≤ k)
    (hs : ∀ x, u ≤ dist x (F.position z) → dist x (F.position z) ≤ 8*u → f x ≤ k^(-(4:ℝ)))
    {I : Finset Site} (hd : F.CoversField (F.band u v z f) I) :
    Price.mean I (F.site g) (fun σ => |F.weight (F.band u v z f) σ-1|) ≤
      C * (max 1 u)^3 * k^(-(4:ℝ)) := by
  have hp := zero_lt_one.trans_le hk
  have hi := hf.band F z hu hv.1
  have hr : (max 1 u)^3 * k^(-(4:ℝ)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (max_le hk hur) 3) (rpow_nonneg hp.le _)).trans ?_
    rw [← rpow_natCast,← rpow_add hp]
    exact rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  rw [mul_assoc]
  refine h rfl ht hρ hg hi.toCompactSource hi.nonneg _ (le_max_left ..) _
    ⟨by positivity,hr⟩ ?_ z (fun y hy => (Band.placement hu hv _ _ _ y hy).2.trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))) I hd
  intro x
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hb)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hx : F.band u v z f x = 0
  · rw [hx]; positivity
  obtain ⟨ha,hb'⟩ := Band.placement hu hv _ _ _ x hx
  exact (Band.upper hf F z u v x).trans (hs x ha hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
