module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Axis
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! A doubled step splits into a single step and a sum of two translates.
The mixed differences inherit pointwise bounds from either coordinate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

local notation "Sequence" => (ℕ → ℕ → ℝ)
local notation "Operator" => Module.End ℝ Sequence

def value (h p a q b : ℕ) (f : Sequence) (i j : ℕ) : ℝ :=
  ((dx h ^ p * dx (2*h) ^ a) * (dy h ^ q * dy (2*h) ^ b)) f i j

private theorem step {D E : Operator} (he : E + D^2 = (2:ℝ) • D) (p a : ℕ) :
    (2:ℝ) • (D^(p+1) * E^a) = D^p * E^(a+1) + D^(p+2) * E^a := by
  rw [pow_succ D p,pow_succ' E a,pow_add D p 2]
  calc
    _ = D^p * (((2:ℝ) • D) * E^a) := by rw [smul_mul_assoc,mul_smul_comm,mul_assoc]
    _ = _ := by rw [← he,add_mul,mul_add,← mul_assoc (D^p) (D^2)]

theorem value_x (h p a q b : ℕ) (f : Sequence) (i j : ℕ) :
    2 * value h (p+1) a q b f i j = value h p (a+1) q b f i j + value h (p+2) a q b f i j := by
  have he := congrArg (fun T : Operator => (T * (dy h ^ q * dy (2*h) ^ b)) f i j)
    (step (dx_double h) p a)
  simpa only [smul_mul_assoc,add_mul,LinearMap.smul_apply,LinearMap.add_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,value] using he

theorem value_y (h p a q b : ℕ) (f : Sequence) (i j : ℕ) :
    2 * value h p a (q+1) b f i j = value h p a q (b+1) f i j + value h p a (q+2) b f i j := by
  have he := congrArg (fun T : Operator => ((dx h ^ p * dx (2*h) ^ a) * T) f i j)
    (step (dy_double h) q b)
  simpa only [mul_smul_comm,mul_add,LinearMap.smul_apply,LinearMap.add_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,value] using he

theorem value_double (h a b : ℕ) (f : Sequence) (i j : ℕ) :
    value h 0 a 0 b f i j = value (2*h) a 0 b 0 f i j := by
  simp only [value,pow_zero,one_mul,mul_one]

theorem value_single (h p q : ℕ) (f : Sequence) (i j : ℕ) :
    value h p 0 q 0 f i j = (dx h ^ p * dy h ^ q) f i j := by
  simp only [value,pow_zero,mul_one]

private def translateSum (D : Operator) : Operator := (2:ℝ) • 1 - D

private theorem factor {D E : Operator} (he : E + D^2 = (2:ℝ) • D) (p a : ℕ) :
    D^p * E^a = translateSum D ^ a * D^(p+a) := by
  have hc : Commute (translateSum D) D := by
    show translateSum D * D = D * translateSum D
    rw [translateSum,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have he' : E = translateSum D * D := by
    rw [translateSum,sub_mul,smul_mul_assoc,one_mul,← pow_two]
    exact eq_sub_of_add_eq he
  rw [he',hc.mul_pow,← mul_assoc,(hc.symm.pow_pow p a).eq,mul_assoc,← pow_add]

private def BoundedBy (C : ℝ) (f : Sequence) : Prop := ∀ i j, |f i j| ≤ C

private def doubles (T : Operator) : Prop :=
  ∀ {C : ℝ} {f : Sequence}, BoundedBy C f → BoundedBy (2*C) (T f)

private theorem power_bound {T : Operator} (hT : doubles T) (n : ℕ)
    {C : ℝ} {f : Sequence} (hf : BoundedBy C f) : BoundedBy (2^n*C) ((T^n) f) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul,one_apply_eq_self] using hf
  | succ n ih =>
    rw [pow_succ' T,pow_succ' (2:ℝ),mul_assoc]
    exact hT ih

private theorem sum_bound {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) : |x+y| ≤ 2*C := by
  rw [two_mul]
  exact (abs_add_le x y).trans (add_le_add hx hy)

private theorem dx_doubles (h : ℕ) : doubles (dx h) := by
  intro C f hf i j
  rw [dx_apply,sub_eq_add_neg]
  exact sum_bound (hf i j) (by simpa only [abs_neg] using hf (i+h) j)

private theorem dy_doubles (h : ℕ) : doubles (dy h) := by
  intro C f hf i j
  rw [dy_apply,sub_eq_add_neg]
  exact sum_bound (hf i j) (by simpa only [abs_neg] using hf i (j+h))

private theorem sum_x_doubles (h : ℕ) : doubles (translateSum (dx h)) := by
  intro C f hf i j
  change |2*f i j - dx h f i j| ≤ 2*C
  rw [dx_apply,show 2*f i j - (f i j - f (i+h) j) = f i j + f (i+h) j by ring]
  exact sum_bound (hf i j) (hf (i+h) j)

private theorem sum_y_doubles (h : ℕ) : doubles (translateSum (dy h)) := by
  intro C f hf i j
  change |2*f i j - dy h f i j| ≤ 2*C
  rw [dy_apply,show 2*f i j - (f i j - f i (j+h)) = f i j + f i (j+h) by ring]
  exact sum_bound (hf i j) (hf i (j+h))

private theorem blocks_commute (h p a q b : ℕ) :
    Commute (dx h ^ p * dx (2*h) ^ a) (dy h ^ q * dy (2*h) ^ b) :=
  (((dx_dy h h).pow_pow p q).mul_right ((dx_dy h (2*h)).pow_pow p b)).mul_left
    (((dx_dy (2*h) h).pow_pow a q).mul_right ((dx_dy (2*h) (2*h)).pow_pow a b))

theorem value_bound (h p a q b : ℕ) (f : Sequence) (i j : ℕ) {C : ℝ}
    (hf : ∀ i j, |f i j| ≤ C) : |value h p a q b f i j| ≤ 2^(p+a+q+b)*C := by
  have he := power_bound (dx_doubles h) p (power_bound (dx_doubles (2*h)) a
    (power_bound (dy_doubles h) q (power_bound (dy_doubles (2*h)) b hf))) i j
  have hp : (2:ℝ)^(p+a+q+b)*C = 2^p*(2^a*(2^q*(2^b*C))) := by
    simp only [pow_add,mul_assoc]
  rw [hp]
  exact he

theorem value_bound_x (h p a q b : ℕ) (f : Sequence) (i j : ℕ) {C : ℝ}
    (hf : ∀ i j, |(dx h ^ (p+a)) f i j| ≤ C) : |value h p a q b f i j| ≤ 2^(a+q+b)*C := by
  rw [value,(blocks_commute h p a q b).eq,factor (dx_double h) p a]
  have he := power_bound (dy_doubles h) q (power_bound (dy_doubles (2*h)) b
    (power_bound (sum_x_doubles h) a hf)) i j
  have hp : (2:ℝ)^(a+q+b)*C = 2^q*(2^b*(2^a*C)) := by rw [pow_add,pow_add]; ring
  rw [hp]
  exact he

theorem value_bound_y (h p a q b : ℕ) (f : Sequence) (i j : ℕ) {C : ℝ}
    (hf : ∀ i j, |(dy h ^ (q+b)) f i j| ≤ C) : |value h p a q b f i j| ≤ 2^(p+a+b)*C := by
  rw [value,factor (dy_double h) q b]
  have he := power_bound (dx_doubles h) p (power_bound (dx_doubles (2*h)) a
    (power_bound (sum_y_doubles h) b hf)) i j
  have hp : (2:ℝ)^(p+a+b)*C = 2^p*(2^a*(2^b*C)) := by
    simp only [pow_add,mul_assoc]
  rw [hp]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
