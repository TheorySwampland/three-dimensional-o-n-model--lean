module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Vacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both distant openings satisfy the same weak-source estimate. The
local slope uses the center of the opening as its base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

def dose (A r : ℝ) := strength A 2 * r^(-(17/4:ℝ))

theorem dose_bound (ha : 1 ≤ A) (hr : strength A 2 ≤ r) :
    dose A r ∈ Ioc (0:ℝ) 1 ∧ dose A r*r^3 ≤ 1 := by
  have hs : 1 ≤ strength A 2 :=
    one_le_mul_of_one_le_of_one_le ha (one_le_rpow (by norm_num) (by norm_num))
  have hp := zero_lt_one.trans_le (hs.trans hr)
  have hi := strength_pos ha two_pos
  have he : dose A r * r^3 ≤ 1 := by
    rw [dose,mul_assoc,← rpow_natCast,← rpow_add hp,
      show -(17/4:ℝ) + ((3:ℕ):ℝ) = -5/4 by norm_num]
    exact dilute_one hs hr
  have hh : 0 < dose A r := mul_pos hi (rpow_pos_of_pos hp _)
  exact ⟨⟨hh,(le_mul_of_one_le_right hh.le (one_le_pow₀ (hs.trans hr))).trans he⟩,he⟩

theorem dose_at (hf : Decay σ A c f) (ha : 1 ≤ A) (hr : strength A 2 ≤ r)
    (hz : ∀ y, dist y (F.position z) ≤ r/10^5 → r ≤ 2*depth (y-c)) :
    Fee.Dose F f z r (dose A r) σ := by
  have hp := (strength_pos ha two_pos).trans_le hr
  have h₀ := hz (F.position z) (by rw [dist_self]; positivity)
  have he := rpow_le_rpow_of_nonpos (half_pos hp) (show r/2 ≤ depth (F.position z-c) by
    linarith only [h₀]) (by norm_num : -(17/4:ℝ) ≤ 0)
  obtain ⟨h₁,h₂⟩ := dose_bound ha hr
  refine ⟨h₁,h₂,fun y hy => height hf ha two_pos hp (hz y hy),fun y hy => ?_⟩
  refine (hf.smooth y _ hy).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left he (zero_le_one.trans ha)).trans_eq ?_) (by positivity))
  rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),neg_neg]
  unfold dose strength
  ring

theorem near_dose (hf : Decay σ A c f) (ha : 1 ≤ A) (hr : strength A 2 ≤ depth c) :
    Fee.Dose F f 0 (depth c) (dose A (depth c)) σ := by
  refine dose_at hf ha hr ?_
  intro y hy
  rw [Frame.position_zero,dist_zero_right] at hy
  unfold depth at hy ⊢
  have he := norm_le_norm_sub_add c y
  rw [norm_sub_rev] at he
  linarith only [he,hy,norm_nonneg y]

theorem far_dose (hf : Decay σ A c f) (ha : 1 ≤ A) (hr : strength A 2 ≤ R)
    (he : 4*depth c ≤ R) (hz : ‖F.position z‖ = R) :
    Fee.Dose F f z R (dose A R) σ := by
  refine dose_at hf ha hr ?_
  intro y hy
  unfold depth at he ⊢
  rw [dist_comm,dist_eq_norm] at hy
  linarith only [norm_le_norm_sub_add (F.position z) y,norm_le_norm_sub_add y c,he,hy,hz,
    norm_nonneg c]

theorem regular (hf : Decay σ A c f) (ha : 1 ≤ A) (hb : 34*b ≤ 1) (y : Point 2) :
    Source.Cloud.Regular f y σ A b := by
  intro x hx
  refine (hf.smooth x y (hx.trans hb)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zero_le_one.trans ha)
    (rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
      (by norm_num))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
