module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiating the stereographic weight along the time axis.
The first derivative is dominated by the weight itself. On the
positive half space a short shift changes it by a uniform factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)

variable {d s : ℝ}

def tick (s : ℝ) : Point 2 := Pi.single 0 s

theorem tick_zero : tick 0 = 0 := Pi.single_zero _
theorem tick_time (s : ℝ) : tick s 0 = s := Pi.single_eq_same _ _

theorem along_sq (x : Point 2) (s : ℝ) :
    radius (x + tick s)^2 = (x 0 + s)^2 + x 1^2 + x 2^2 := by
  rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three]
  simp [tick]

theorem bound_time (x : Point 2) : |x 0| ≤ 1 + radius x ^ 2 / 4 := by
  have h := along_sq x 0
  rw [tick_zero,add_zero,add_zero] at h
  rw [h]
  nlinarith only [sq_nonneg (|x 0| - 2),sq_abs (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

def rate (d : ℝ) (x : Point 2) : ℝ := -(d/2) * x 0 * Sphere.weight (d+1) x

theorem derivative (d : ℝ) (x : Point 2) (s : ℝ) :
    HasDerivAt (fun t => Sphere.weight d (x + tick t)) (rate d (x + tick s)) s := by
  have h : HasDerivAt (fun t => 1 + radius (x + tick t)^2/4) ((x 0 + s)/2) s := by
    simp_rw [along_sq]
    have hd := ((((((hasDerivAt_id' s).const_add (x 0)).pow 2).add_const
      (x 1^2)).add_const (x 2^2)).div_const 4).const_add 1
    convert hd using 1
    norm_num
    ring
  refine (h.rpow_const (p := -d) (.inl (by positivity))).congr_deriv ?_
  rw [rate,Sphere.weight,Pi.add_apply,tick_time,show -(d+1) = -d-1 by ring]
  ring

theorem rate_le (hd : 0 ≤ d) (x : Point 2) :
    ‖rate d x‖ ≤ d/2 * Sphere.weight d x := by
  rw [rate,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ d/2),
    abs_of_pos (weight_pos _ _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (bound_time x) (weight_pos _ _).le).trans_eq ?_
  rw [Sphere.weight,Sphere.weight,mul_comm,← Real.rpow_add_one (by positivity : 0 < 1 + radius x ^ 2 / 4).ne']
  congr 1
  ring

theorem short (hd : d ∈ Icc (0:ℝ) 3) (hs : s ∈ Icc (0:ℝ) 1)
    {x : Point 2} (hx : 0 ≤ x 0) :
    Sphere.weight d (x + tick s) ≤ Sphere.weight d x ∧
    Sphere.weight d x ≤ (1 + 26*s) * Sphere.weight d (x + tick s) := by
  let A := 1 + radius x^2/4
  let B := 1 + radius (x + tick s)^2/4
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have ha := zero_lt_one.trans_le hA
  have hb : B = A + s * x 0 / 2 + s^2/4 := by
    have h := along_sq x 0
    rw [tick_zero,add_zero,add_zero] at h
    unfold B A
    rw [along_sq,h]
    ring
  have hB : A ≤ B := by
    rw [hb]
    have := hs.1
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h₁ : B ≤ (1 + 2*s) * A := by
    have ht : x 0 ≤ A := (le_abs_self _).trans (bound_time x)
    rw [hb]
    nlinarith only [mul_le_mul_of_nonneg_left ht hs.1,show 1 ≤ A from hA,
      mul_le_mul_of_nonneg_left hA hs.1,hs.1,hs.2]
  refine ⟨Real.rpow_le_rpow_of_nonpos ha hB (neg_nonpos.mpr hd.1),?_⟩
  change A^(-d) ≤ (1+26*s)*B^(-d)
  rw [Real.rpow_neg ha.le,Real.rpow_neg (ha.trans_le hB).le,← div_eq_mul_inv,le_div_iff₀
    (Real.rpow_pos_of_pos (ha.trans_le hB) d),inv_mul_eq_div,← Real.div_rpow
      (ha.trans_le hB).le ha.le]
  refine (Real.rpow_le_rpow_of_exponent_le ((one_le_div ha).mpr hB) hd.2).trans ?_
  rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  refine (pow_le_pow_left₀ (div_nonneg (ha.trans_le hB).le ha.le) ((div_le_iff₀ ha).mpr h₁) 3).trans ?_
  nlinarith only [pow_le_of_le_one hs.1 hs.2 (by decide : 2 ≠ 0),
    pow_le_of_le_one hs.1 hs.2 (by decide : 3 ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
