module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Strength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the centered price to both distance bounds below the power threshold. -/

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

theorem center_price (hp : 0 ≤ P) (ht : 0 ≤ T) (hz : 0 ≤ Z)
    (hx : depth x ≤ gate K C L c)
    (hv : |V| ≤ P*(T*ρ^(9/4:ℝ)) * (Z*(light K C p ρ L ^ 160 * depth c^(-3-β))
        * high K C ρ L c x ^ portion C β)) :
    |V| ≤ inward P T Z K * ρ^(11/5:ℝ) * L^central C β * depth c^(-3-β/2) := by
  have hk := h.amp
  have hr := h.ratio.1
  have hw := h.width
  have hd := depth_pos c
  have hm := h.mild hx
  rw [mul_rpow (zero_le_one.trans hw) hd.le] at hm
  have hh : 0 < high K C ρ L c x := by
    have := depth_pos x
    unfold high radius
    positivity
  have hl := mul_le_mul_of_nonneg_right h.lit (by positivity : 0 ≤ depth c^(-3-β))
  have hi := mul_le_mul (mul_le_mul_of_nonneg_left hl hz) hm (by positivity) (by positivity)
  have he := h.residual
  unfold inward central
  rw [rpow_add (zero_lt_one.trans_le hw),show -3-β/2 = (-3-β)+β/2 by ring, rpow_add hd]
  refine hv.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_)
  refine le_trans (b := 4*P*T*Z*K^162 *
    (ρ^(9/4:ℝ)*ρ^(-(1/100:ℝ))*ρ^(-(1/100:ℝ))) *
    (L^(160*C)*L^(β/2)) * (depth c^(-3-β)*depth c^(β/2))) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)) (by positivity)


theorem inward_price (hk : 0 ≤ N) (hx : depth x ≤ gate K C L c)
    (hv : |V| ≤ N*ρ^(11/5:ℝ)*L^central C β * depth c^(-3-β/2)) :
    Two (β/2) (1000*C) (N*(4*K)^3) ρ L c x V := by
  have hm := h.amp
  have hr := h.ratio.1
  have hl := h.width
  have hc := h.cost
  have hb := h.size
  have hd := depth_one c
  have hh := depth_one x
  have hu : central C β + reach C*3 ≤ 1000*C := by
    unfold central reach
    linarith only [hc,hb.2]
  have ha : 0 ≤ central C β := by unfold central; linarith only [hc,hb.1]
  have hn : N ≤ N*(4*K)^3 := le_mul_of_one_le_right hk
    (one_le_pow₀ (by linarith only [hm]))
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity))
      (rpow_le_rpow_of_exponent_le hl (by linarith only [hu,h.threshold]))
        (by positivity) (by positivity)) (by positivity)),?_⟩
  rw [rpow_neg (zero_le_one.trans hh),← div_eq_mul_inv,le_div_iff₀ (by positivity)]

  have hd' : depth c^(-3-β/2) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le hd (by linarith only [hb.1] : -3-β/2 ≤ 0)).trans_eq
      (rpow_zero _)
  have he := hv.trans (mul_le_of_le_one_right (by positivity) hd')
  have hf := he.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans hl) (le_mul_of_one_le_right (by positivity) hd) ha)
    (by positivity))
  have hx' : depth x^(5/2:ℝ) ≤ (4*K)^3*(L*depth c)^(reach C*3) := by
    refine (rpow_le_rpow_of_exponent_le hh (by norm_num : (5/2:ℝ) ≤ 3)).trans ?_
    rw [show (3:ℝ) = (3:ℕ) by norm_num, rpow_natCast, rpow_mul_natCast (zero_le_one.trans h.product),
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hx _
  refine (mul_le_mul hf hx' (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.product hu)
    (by positivity))
  rw [rpow_add (zero_lt_one.trans_le h.product)]
  exact le_of_eq (by ring)

end Scale
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
