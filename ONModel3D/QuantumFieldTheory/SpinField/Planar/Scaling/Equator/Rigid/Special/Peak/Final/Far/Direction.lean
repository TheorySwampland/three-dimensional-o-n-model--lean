module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive segment has a bounded local perturbation and the same scalar modulus at every point. -/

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
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Tail.Middle (base bump moved)
open Equator.Quiet.Profile.Insertion (cut_mem cut_zero)
open Stress.Fixed.Gap.Screen.Positive.Exterior (moved_box)

namespace Patch

variable (h : Patch F S z f H b R) (o : Opening F S z ω X a l q x b u R ε U C A)
include h o

theorem regularity (ht : t ∈ Icc (0:ℝ) 1) :
    Cloud.Regular (moved F z f (aperture R) t) (F.position z) S.σ S.H b := by
  intro y hy
  have hh := o.stage.aperture.2
  have hr := zero_lt_one.trans_le h.radius
  have hd : 0 < dose R := by unfold dose; positivity
  rw [Middle.near F f z _ t y (by linarith only [hy,hh]),Middle.near F f z _ t _ (by simp),
    dose_eq h.radius,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg ht.1,abs_mul,abs_of_pos (inv_pos.mpr hd)]
  refine (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hd.le) (abs_nonneg _)) ht.2).trans ?_
  rw [← div_eq_inv_mul,div_le_iff₀ hd,mul_right_comm]
  exact h.regular y hy

theorem window : Window F S.P (base F z f) (bump F z f (aperture R)) (F.mass (base F z f)) := by
  have hs := o.stage
  have hf := h.positive.blank F (1/100) z
  have hg := h.bump_price
  refine ⟨hs.ready.smooth,hf,⟨hg.toCompactSource,fun y => ⟨(hg.range y).1,
    (hg.range y).2.trans h.unit⟩⟩,le_rfl,⟨z,?_⟩,by rw [one_mul]; exact one_le_exp hs.ready.time,
    hs.size⟩
  have hh := Frame.covers_removed hs.ready.smooth hs.ready.large
    (by linarith only [hs.fine] : F.ρ ≤ 1/100) z f
  have hz := hh.mono (moved_box z (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ)*(1/100) ≤ 1) (exp_pos F.t).le)))
  intro y hy
  exact hz y fun he => hy (by simp only [Middle.bump,Pi.smul_apply,he,smul_zero])

theorem price (hd : Decay F.ν B S.P.A K S.N ε T) (ha : Band.Allow F.ν B K) (hk : 1 ≤ K)
    (ht : T ≤ R) (he : max T (10^6) ≤ exp F.t) (hi : Interpolation R (10*ε) A) :
    |cov F f X (Cloud.leg F a u z f ω)| ≤ R^(-(25/8:ℝ)) := by
  have hg := o.guard (h.positive.blank F (1/100) z) h.unit (h.thin.blank h.positive F _ _)
    h.size h.small (Middle.blank F f z) hk ha ((le_max_right ..).trans he)
  have hh := o.restore (h.window o) (hd rfl ((le_max_left ..).trans he) ht hg)
    (Middle.blank F f z) (fun _ => h.along) (fun _ => h.regularity o) hi
  change |cov F (moved F z f (aperture R) (dose R)) X
    (Cloud.leg F a u z (moved F z f (aperture R) (dose R)) ω)| ≤ _ at hh
  have hr := zero_lt_one.trans_le h.radius
  rw [← dose_eq h.radius,Middle.finish _ _ _ (by unfold aperture; positivity)] at hh
  exact hh

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
