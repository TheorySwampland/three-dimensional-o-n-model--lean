module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Heat.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the ordinary radial derivative, the
dilation derivative, and the change under a short time shift. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial

open Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open MirrorCap.Shift (short tick)

variable {d U A C K s x y : ℝ} {f : ℝ → ℝ}

theorem Regular.lipschitz (h : Regular f) (hk : ∀ t, |t| ≤ 1 → |deriv f t| ≤ K)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |f x - f y| ≤ K * |x-y| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ ht => (h.derivative (abs_le.mpr ht)).hasDerivWithinAt)
    (fun t ht => hk t (abs_le.mpr ht)) (convex_Icc (-1:ℝ) 1)
    (abs_le.mp hy) (abs_le.mp hx)

theorem axis_weight (x : Point 2) : axis x = 2*Sphere.weight 1 x - 1 := by
  rw [← z_axis,z,w,den,Sphere.weight,rpow_neg_one]

theorem weight_shift (hd : d ∈ Icc (0:ℝ) 3) (hs : s ∈ Ioc (0:ℝ) 1)
    {x : Point 2} (hx : 0 ≤ x 0) :
    |Sphere.weight d x - Sphere.weight d (x+tick s)| ≤ 26*s*Sphere.weight d x := by
  obtain ⟨h₁,h₂⟩ := short hd ⟨hs.1.le,hs.2⟩ hx
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : 0 ≤ (26:ℝ)) hs.1.le)]

theorem axis_shift (hs : s ∈ Ioc (0:ℝ) 1) {x : Point 2} (hx : 0 ≤ x 0) :
    |axis x - axis (x+tick s)| ≤ 52*s := by
  rw [axis_weight,axis_weight,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos two_pos]
  have hh := weight_shift (d := 1) (by norm_num) hs hx
  have hh' := mul_le_of_le_one_right (mul_nonneg (by norm_num : 0 ≤ (26:ℝ)) hs.1.le)
    (Sphere.weight_le zero_le_one x)
  linarith only [hh,hh']

theorem Regular.heat (h : Regular f) (hd : d ∈ Icc (0:ℝ) 3) (hU : 0 < U)
    (hu : Upper d A (radial d U f)) :
    ∃ C, 0 < C ∧ Heat.Smooth d A C (radial d U f) := by
  obtain ⟨K,hK,hk⟩ := h.bound
  refine ⟨78*U*K,by positivity,hu,h.smooth _ _,fun s hs x hx => ?_⟩
  let y := x+tick s
  have hh : 0 ≤ x 0 := le_of_lt hx
  have hp := (Sphere.weight_pos d x).le
  have hf : |f (axis x) - f (axis y)| ≤ K * (52*s) :=
    (h.lipschitz (fun _ ht => (hk _ ht).2) (axis_abs _) (axis_abs _)).trans
      (mul_le_mul_of_nonneg_left (axis_shift hs hh) hK.le)
  have he : radial d U f x - radial d U f y =
      U*Sphere.weight d x * (f (axis x)-f (axis y)) +
      U*(Sphere.weight d x-Sphere.weight d y)*f (axis y) := by
    simp only [radial,source,Function.comp_apply]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg hU.le hp),abs_mul,abs_mul,abs_of_pos hU]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf (mul_nonneg hU.le hp))
    (mul_le_mul (mul_le_mul_of_nonneg_left (weight_shift hd hs hh) hU.le)
      (hk _ (axis_abs y)).1 (abs_nonneg _) ?_)).trans_eq (by ring)
  exact mul_nonneg hU.le (mul_nonneg (mul_nonneg (by norm_num) hs.1.le) hp)

theorem bounded (hd : d ∈ Icc (0:ℝ) 3) (hU : 0 < U)
    (hk : ∀ t, |t| ≤ 1 → |f t| ≤ K ∧ |deriv f t| ≤ K) (r : ℝ) :
    |raw d U f r| ≤ U*K*factor d r ∧
      |slope d U f r| ≤ 3*U*K*factor d r ∧
      |drift d U f r| ≤ 4*U*K*factor d r := by
  obtain ⟨h₁,h₂⟩ := hk _ (z_abs r)
  have hK := (abs_nonneg _).trans h₁
  have hp := factor_pos d r
  have hm := mul_pos hU hp
  have h₃ := (mul_le_of_le_one_left (abs_nonneg (deriv f (z r))) (w_le r)
    ).trans h₂
  refine ⟨?_,?_,?_⟩
  · rw [raw,abs_mul,abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_left h₁ hm.le).trans_eq (by ring)
  · rw [slope,abs_mul,abs_of_pos hm,abs_mul,abs_neg]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (u_abs r)).trans
      (abs_add_le _ _)) hm.le).trans ?_
    rw [abs_mul,abs_of_nonneg (div_nonneg hd.1 zero_le_two),abs_mul,abs_of_pos (w_pos _)]
    have ha := mul_le_mul_of_nonneg_left h₁ (div_nonneg hd.1 zero_le_two)
    refine (mul_le_mul_of_nonneg_left (add_le_add ha h₃) hm.le).trans ?_
    have hb : d/2*K + K ≤ 3*K := by linarith only [mul_le_mul_of_nonneg_right hd.2 hK,hK]
    exact (mul_le_mul_of_nonneg_left hb hm.le).trans_eq (by ring)
  rw [drift,abs_mul,abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hm.le).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_nonneg hd.1]
  have ha : u r^2 ≤ 1 := by linarith only [circle r,sq_nonneg (z r)]
  have hb := (mul_le_of_le_one_right hd.1 (z_abs r)).trans hd.2
  exact (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans h₂)
    (mul_le_mul hb h₁ (abs_nonneg _) (by norm_num))) hm.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial
