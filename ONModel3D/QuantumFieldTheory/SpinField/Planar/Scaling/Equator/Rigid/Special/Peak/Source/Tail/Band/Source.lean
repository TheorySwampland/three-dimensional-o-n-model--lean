module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One patch bound handles both kinds of annulus. At the center use the radial decay. At the distant insertion use the separation from the center throughout the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}


namespace Band

def Thin (B : ℝ) (f : Point 2 → ℝ) :=
  ∀ x, f x ≤ B*(1+‖x‖)^(-(17/4:ℝ))

theorem Thin.source (h : Thin B f) (hf : PositiveSource f M) (hB : 0 ≤ B) : PositiveSource f B :=
  ⟨hf.toCompactSource, fun y => ⟨(hf.range _).1,(h y).trans
    (mul_le_of_le_one_right hB (rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)))⟩⟩

theorem Thin.blank (h : Thin B f) (hf : PositiveSource f M) (F : Frame) (u : ℝ) (z : Site) :
    Thin B (F.blank u z f) :=
  fun y => (Frame.blank_le hf.nonneg _ _ _ y).trans (h y)

theorem upper (hf : PositiveSource f B) (F : Frame) (z : Site) (u v : ℝ) (x : Point 2) :
    F.band u v z f x ≤ f x :=
  (sub_le_self _ ((hf.blank F v z).range x).1).trans (Frame.blank_le hf.nonneg _ _ _ x)

theorem placement (hu : 0 < u) (hv : v ∈ Icc u (2*u)) (F : Frame) (f : Point 2 → ℝ)
    (z : Site) (x : Point 2) (hx : F.band u v z f x ≠ 0) :
    u ≤ dist x (F.position z) ∧ dist x (F.position z) ≤ 8*u := by
  have hl : u < dist x (F.position z) :=
    lt_of_not_ge fun h => hx (Frame.band_zero hu hv.1 (.inl h))
  have hr : dist x (F.position z) < 4*v :=
    lt_of_not_ge fun h => hx (Frame.band_zero hu hv.1 (.inr h))
  exact ⟨hl.le,by linarith only [hr,hv.2]⟩

theorem inner (h : Allow F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hf : PositiveSource f B) (hm : Thin B f) (hu : 1 ≤ u) (hv : v ∈ Icc u (2*u))
    {D : Finset Site} (hd : F.CoversField (F.band u v 0 f) D) :
    Price.mean D (F.site (F.removed u 0 f)) (fun σ => |F.weight (F.band u v 0 f) σ-1|) ≤
      C * u^(-5/4:ℝ) := by
  have hp := zero_lt_one.trans_le hu
  have hg := hf.band F 0 hp hv.1
  have hb := (hf.range 0).1.trans (hf.range 0).2
  refine h rfl ht hρ (hf.removed F u 0) hg.toCompactSource hg.nonneg u hu _
    ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hu (by norm_num)⟩ ?_ 0
    (fun x hx => (placement hp hv _ _ _ x hx).2) D hd
  intro y
  by_cases hy : F.band u v 0 f y = 0
  · rw [hy,mul_zero]; positivity
  have he := (placement hp hv F f 0 y hy).1
  rw [Frame.position_zero,dist_zero_right] at he
  have hs := rpow_le_rpow_of_nonpos hp (he.trans (le_add_of_nonneg_left zero_le_one))
    (by norm_num : -(17/4:ℝ) ≤ 0)
  refine (mul_le_mul_of_nonneg_left ((upper hf F 0 u v y).trans
    ((hm y).trans (mul_le_mul_of_nonneg_left hs hb))) (pow_nonneg hp.le 3)).trans_eq ?_
  rw [mul_left_comm,← rpow_natCast,← rpow_add hp]
  norm_num



theorem remote (h : Allow F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hf : PositiveSource f B) (hm : Thin M f) (hM : 0 ≤ M)
    (hB : M*2^(17/4:ℝ) ≤ B) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (hR : 1 ≤ R) (hz : ‖F.position z‖ = R) (hr : 16*u ≤ R)
    {D : Finset Site} (hd : F.CoversField (F.band u v z f) D) :
    Price.mean D (F.site (F.blank v z f)) (fun σ => |F.weight (F.band u v z f) σ-1|) ≤
      C * ((max 1 u)^3 * R^(-(17/4:ℝ))) := by
  have hp := zero_lt_one.trans_le hR
  have hg := hf.band F z hu hv.1
  have hb := (hf.range 0).1.trans (hf.range 0).2
  have hi : max 1 u ≤ R := max_le hR (by linarith only [hr,hu])
  have hj : (max 1 u)^3 * R^(-(17/4:ℝ)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 3)
      (rpow_nonneg hp.le _)).trans ?_
    rw [← rpow_natCast,← rpow_add hp]
    exact rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  refine h rfl ht hρ (hf.blank F v z) hg.toCompactSource hg.nonneg _ (le_max_left ..)
    _ ⟨by positivity,hj⟩ ?_ z (fun y hy => (placement hu hv _ _ _ y hy).2.trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))) D hd
  intro y
  rw [mul_left_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hy : F.band u v z f y = 0
  · rw [hy]; positivity
  have hi' := norm_le_norm_sub_add (F.position z) y
  rw [← dist_eq_norm,dist_comm,hz] at hi'
  have hh : R/2 ≤ 1+‖y‖ := by linarith only [hi',hr,(placement hu hv _ _ _ y hy).2]
  have hs := rpow_le_rpow_of_nonpos (half_pos hp) hh (by norm_num : -(17/4:ℝ) ≤ 0)
  refine (upper hf F z u v y).trans ((hm y).trans
    ((mul_le_mul_of_nonneg_left hs hM).trans ?_))
  rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    neg_neg,mul_comm (R^(-(17/4:ℝ))),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hB (by positivity)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
