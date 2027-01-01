module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place a positive bump with the fourth power dose at the distant endpoint. -/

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

def aperture (R : ℝ) := R^(16/17:ℝ)

theorem dose_eq (hR : 1 ≤ R) : Tail.dose (aperture R) = dose R := by
  rw [Tail.dose,aperture,dose,← rpow_mul (zero_le_one.trans hR)]
  norm_num

structure Patch (F : Frame) {B : ℝ} (S : Schedule F.ν B) (z : Site) (f : Point 2 → ℝ)
    (H b R : ℝ) : Prop where
  unit : 1 ≤ B
  source : PositiveSource f (B-1)
  thin : Band.Thin H f
  size : 0 ≤ H
  small : H*2^(17/4:ℝ) ≤ R^(1/8:ℝ)
  radius : 1 ≤ R
  position : ‖F.position z‖ = R
  regular : ∀ y, dist y (F.position z) ≤ 34*b →
    |f y - f (F.position z)| ≤ S.H * dose R * dist y (F.position z)^S.σ

namespace Patch

variable (h : Patch F S z f H b R)
include h

theorem positive : PositiveSource f B :=
  ⟨h.source.toCompactSource,fun x => ⟨(h.source.range x).1,
    (h.source.range x).2.trans (sub_le_self _ zero_le_one)⟩⟩

theorem bump_price : PositiveSource (bump F z f (aperture R)) 1 := by
  have hg := h.source.removed F (1/100) z
  have hr := zero_lt_one.trans_le h.radius
  have hp : 0 < dose R := by unfold dose; positivity
  rw [Middle.bump,dose_eq h.radius]
  refine ⟨⟨hg.integrable.smul _,hg.compact.smul_left (f := fun _ => (dose R)⁻¹)⟩,?_⟩
  intro y
  refine ⟨mul_nonneg (inv_pos.mpr hp).le (hg.range y).1,?_⟩
  change (dose R)⁻¹ * (f y * _) ≤ 1
  rw [← div_eq_inv_mul,div_le_iff₀ hp,one_mul]
  rcases le_total (dist y (F.position z)) (4*(1/100)) with hy|hy
  · have hi := norm_le_norm_sub_add (F.position z) y
    rw [← dist_eq_norm,dist_comm,h.position] at hi
    exact (mul_le_of_le_one_right (h.source.range y).1 (cut_mem _ _).2).trans
      (offset h.size (h.small.trans (rpow_le_rpow_of_exponent_le h.radius (by norm_num)))
        h.thin h.radius (by linarith only [hy,hi,hr]))
  rw [dist_eq_norm] at hy
  rw [cut_zero (by norm_num : (0:ℝ)<1/100) hy,mul_zero]
  exact hp.le

theorem along (ht : t ∈ Icc (0:ℝ) 1) : PositiveSource (moved F z f (aperture R) t) B := by
  have hf := h.source.blank F (1/100) z
  have hg := h.bump_price
  refine ⟨Expansion.compact hf.toCompactSource hg.toCompactSource _,fun y =>
    ⟨add_nonneg (hf.range y).1 (mul_nonneg ht.1 (hg.range y).1),?_⟩⟩
  change base F z f y + t*bump F z f (aperture R) y ≤ B
  exact (add_le_add (hf.range y).2 ((mul_le_of_le_one_left (hg.range y).1 ht.2).trans (hg.range y).2)).trans_eq
    (sub_add_cancel ..)

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
