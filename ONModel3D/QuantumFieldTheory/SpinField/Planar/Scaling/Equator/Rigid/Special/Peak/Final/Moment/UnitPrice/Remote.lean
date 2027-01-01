module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Strength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the distant test amplitude to obtain both distance bounds above the threshold. -/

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

theorem remote_price (hp : 0 ≤ P) (ht : 0 ≤ T) (hz : 0 ≤ Z)
    (hx : gate K C L c ≤ depth x)
    (hv : |V| ≤ P*(T*ρ^(9/4:ℝ)*Chart.tail L c x) *
      (Z*(safe K C p ρ L c ^ 77 + 2*Small K C ρ L c x) *
        high K C ρ L c x ^ portion C β)) :
    |V| ≤ outward P T Z K * ρ^(11/5:ℝ) * (L*depth c)^remote C * depth x^(-(5/2:ℝ)) := by
  have hk := h.amp
  have hr := h.ratio.1
  have hw := h.product
  have hh := depth_pos x
  have hh' : 0 < high K C ρ L c x := by
    have := depth_pos c
    have := h.width
    unfold high radius
    positivity
  have hs := (Chart.tail_mem h.width c x).1
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.distant_tail hx) (by positivity : 0 ≤ T*ρ^(9/4:ℝ))) hp
  have hi := mul_le_mul (mul_le_mul_of_nonneg_left h.travel hz) h.far
    (by positivity) (by positivity)
  have hk' := mul_le_mul hu hi (by
    have hm : 0 < medium K C L c := by unfold medium; positivity
    unfold safe Small
    positivity) (by positivity)
  refine (hv.trans hk').trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.residual (by unfold outward; positivity)) (by positivity))
    (by positivity))

  rw [show -(5/2:ℝ) = -(17/4:ℝ)+3/2+1/4 by norm_num, rpow_add hh, rpow_add hh,
    show remote C = 77*C+6+1 by unfold remote; ring, rpow_add (zero_lt_one.trans_le hw),
    rpow_add (zero_lt_one.trans_le hw),rpow_one]
  unfold outward
  exact le_of_eq (by ring)

theorem outward_price (hn : 0 ≤ N) (hx : gate K C L c ≤ depth x)
    (hv : |V| ≤ N*ρ^(11/5:ℝ)*(L*depth c)^remote C * depth x^(-(5/2:ℝ))) :
    Two (β/2) (1000*C) N ρ L c x V := by
  have hm := h.amp
  have hr := h.ratio.1
  have hl := h.width
  have hc := h.cost
  have hb := h.size
  have hd := depth_one c
  have hh := depth_one x
  have hw := h.product
  have he : remote C + (3+β/2) ≤ reach C := by
    unfold remote reach
    linarith only [hc,hb.2]
  refine ⟨?_, hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hw
      (by unfold remote; linarith only [hc])) (by positivity)) (by positivity))⟩
  have hf := rpow_le_rpow_of_exponent_le hw he
  rw [rpow_add (zero_lt_one.trans_le hw)] at hf
  have hu := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans hd) (le_mul_of_one_le_left (zero_le_one.trans hd) hl)
      (by linarith only [hb.1] : 0 ≤ 3+β/2)) (by positivity : 0 ≤ (L*depth c)^remote C)

  have hy := ((hu.trans hf).trans (le_mul_of_one_le_left (by positivity)
    (by linarith only [hm] : 1 ≤ 4*K))).trans hx
  have hz := hy.trans ((rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_le hh (by norm_num : (1:ℝ) ≤ 5/2)))
  have hj := hz.trans (le_mul_of_one_le_left (by positivity)
    (one_le_rpow hl (by positivity : 0 ≤ 1000*C)))
  refine hv.trans ?_
  rw [show -3-β/2 = -(3+β/2) by ring, rpow_neg (zero_le_one.trans hd),
    rpow_neg (zero_le_one.trans hh),← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (N * _),mul_assoc (N * _) (L^(1000*C))]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

end Scale
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
