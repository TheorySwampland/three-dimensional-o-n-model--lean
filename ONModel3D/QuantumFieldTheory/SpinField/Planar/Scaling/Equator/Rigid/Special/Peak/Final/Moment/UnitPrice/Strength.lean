module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep enough of the small amplitude after paying for both real estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {γ Z T N Q P : ℝ}

namespace Scale

variable (h : Scale K C p β ρ L c x)
include h

theorem residual :
    ρ^(9/4:ℝ)*ρ^(-(1/100:ℝ))*ρ^(-(1/100:ℝ)) ≤ ρ^(11/5:ℝ) := by
  have hr := h.ratio
  rw [← rpow_add hr.1, ← rpow_add hr.1]
  exact rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by norm_num)

theorem lit :
    light K C p ρ L ^ 160 ≤ K^160 * L^(160*C) * ρ^(-(1/100:ℝ)) := by
  have hm := h.ratio
  have hl := h.width
  have hk := h.amp
  rw [light,mul_pow,mul_pow,← rpow_mul_natCast (zero_le_one.trans hl),
    ← rpow_mul_natCast hm.1.le,show C*(160:ℕ) = 160*C by ring]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hm.1 hm.2 (by push_cast; linarith only [h.small]))
    (by positivity)

theorem travel :
    safe K C p ρ L c ^ 77 + 2*Small K C ρ L c x ≤
      3*K^77 * (L*depth c)^(77*C) * ρ^(-(1/100:ℝ)) * depth x^(3/2:ℝ) := by
  have hm := h.ratio
  have hp := hm.1
  have hl := h.product
  have hk := h.amp
  have hx := depth_one x
  have ht : 1 ≤ depth x^(3/2:ℝ) := one_le_rpow hx (by norm_num)

  let V := K^77 * (L*depth c)^(77*C) * ρ^(-(1/100:ℝ)) * depth x^(3/2:ℝ)
  have hs : safe K C p ρ L c ^ 77 ≤ V := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity :
      0 ≤ K^77 * (L*depth c)^(77*C) * ρ^(-(1/100:ℝ))) ht)
    rw [safe,medium,mul_pow,mul_pow,← rpow_mul_natCast (zero_le_one.trans hl),
      ← rpow_mul_natCast hp.le,show C*(77:ℕ) = 77*C by ring]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hp hm.2 (by push_cast; linarith only [h.small]))
      (by positivity)
  have hd : Small K C ρ L c x ≤ V := by
    have hn : K ≤ K^77 := (pow_one K).symm.trans_le (pow_le_pow_right₀ hk (by decide))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hn (rpow_le_rpow_of_exponent_le hl (by linarith only [h.cost] : C ≤ 77*C))
        (by positivity) (by positivity)) (by positivity)) (by positivity)
  exact (add_le_add hs (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by unfold V; ring)


theorem distant_tail (hx : gate K C L c ≤ depth x) :
    Chart.tail L c x ≤ 8^3*2^(17/4:ℝ) * (L*depth c)^(6:ℝ) * depth x^(-(17/4:ℝ)) := by
  have hd₀ := depth_pos c
  have hl := h.width
  have hp := depth_pos x
  have hd : depth x/2 ≤ depth (x-c) := by
    have ht := norm_add_le (x-c) c
    rw [sub_add_cancel] at ht
    have hr := h.center.trans hx
    unfold depth at *
    linarith only [ht,hr]
  have he := rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num : -(17/4:ℝ) ≤ 0)
  rw [div_rpow hp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul] at he
  have ht : (8*L^2)^3 ≤ 8^3*(L*depth c)^(6:ℝ) := by
    rw [show (6:ℝ) = (6:ℕ) by norm_num,rpow_natCast,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (depth_one _)) 6) (by positivity)
  exact (min_le_right _ _).trans ((mul_le_mul ht he
    (rpow_nonneg (depth_pos _).le _) (by positivity)).trans_eq (by ring))

end Scale
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
