module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The ratio for pushing the windows apart

The displacement error has exponent one plus p. The product of the
two predictions contributes an arbitrarily small coefficient at any
exponent below twice p.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


variable {p q B A D T C η : ℝ} {z d l t : ℕ}

/-- Eleven repetitions of the outer-wall estimate, the recentering
factor and the radius of the polynomial support. -/
def dilation : ℕ := 2 * 16^11 * 3

def output (z : ℕ) : ℕ := 17 * dilation * z

def penalty (p q C D T : ℝ) (z : ℕ) :=
  2 * (output z : ℝ)^q * ((1+C*D) * (T * (1/(z:ℝ))^p)^2)

theorem small_penalty (hq : q < 2*p) (hη : 0 < η) (C D T : ℝ) (d : ℕ) :
    ∃ k : ℕ, penalty p q C D T (width d ^ k) ≤ η := by
  have hd : 1 < (width d:ℝ) := by exact_mod_cast (show 1 < width d from width_ge d)
  let R := 2 * ((17*dilation:ℕ):ℝ)^q * ((1+C*D) * T^2)
  have hx := (tendsto_rpow_atTop (sub_pos.mpr hq)).comp (tendsto_pow_atTop_atTop_of_one_lt hd)
  obtain ⟨k,hk⟩ := (hx.eventually_ge_atTop (R/η)).exists
  let m := width d ^ k
  have hm : 0 < (m:ℝ) := by unfold m; have := width_ge d; positivity
  have hh : R/η ≤ (m:ℝ)^(2*p-q) := by
    simpa only [m, Nat.cast_pow, Function.comp_apply] using hk
  refine ⟨k, ?_⟩
  have he : penalty p q C D T m = R / (m:ℝ)^(2*p-q) := by
    rw [penalty, output, Nat.cast_mul, Real.mul_rpow (by positivity) hm.le,
      one_div, Real.inv_rpow hm.le, Real.rpow_sub hm, mul_comm (2:ℝ) p,
      Real.rpow_mul hm.le, Real.rpow_two]
    unfold R
    have hh₁ := Real.rpow_pos_of_pos hm p
    have hh₂ := Real.rpow_pos_of_pos hm q
    field_simp
  change penalty p q C D T m ≤ η
  rw [he, div_le_iff₀ (Real.rpow_pos_of_pos hm _), mul_comm]
  exact (div_le_iff₀ hη).mp hh

theorem terminal_price (hA : 0 ≤ A) (hp : penalty p q C D T z ≤ η) :
    2 * bound A q (output z * r) s ((1+C*D) * (T * (1/(z:ℝ))^p)^2) ≤
      bound A q r s η := by
  rw [bound, bound, Nat.cast_mul, mul_div_assoc,
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ A*((r:ℝ)/s)^q)
  unfold penalty at hh
  linarith only [hh]

def motion (p B D : ℝ) (z : ℕ) :=
  (4*(1+D)) * (3*rate*(output z:ℝ)) * (B * (4*(output z:ℝ))^p)

theorem motion_price (hp : 0 < p) (hq : q ≤ 1+p)
    (hB : 0 < B) (hD : 0 ≤ D) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : 2 ≤ s)
    (hu : motion p B D z ≤ A*η) :
    (4*(1+D)) * (3*rate*((output z*r:ℕ):ℝ)/s) *
      (B * (((output z*r:ℕ):ℝ)/((s/2:ℕ):ℝ))^p) ≤ bound A q r s η := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < ((s/2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hx := div_pos hr' hs'
  have hx' : (r:ℝ)/s ≤ 1 := (div_le_one hs').mpr (by exact_mod_cast hrs)
  have he : ((output z*r:ℕ):ℝ)/((s/2:ℕ):ℝ) ≤ 4*(output z:ℝ)*((r:ℝ)/s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht hs', Nat.cast_mul]
    have hss : (s:ℝ) ≤ 4*((s/2:ℕ):ℝ) := by exact_mod_cast (show s ≤ 4*(s/2) by omega)
    linarith only [mul_le_mul_of_nonneg_left hss (by positivity : 0 ≤ (output z:ℝ) * r)]

  have hrate := rate_pos
  have hh := Real.rpow_le_rpow (by positivity) he hp.le
  rw [Real.mul_rpow (by positivity) hx.le] at hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hB.le)
    (by positivity)).trans ?_
  have hm : 0 ≤ motion p B D z := by unfold motion; positivity
  have hq' := Real.rpow_le_rpow_of_exponent_ge hx hx' hq
  refine le_trans ?_ ((mul_le_mul hu hq' (by positivity) (hm.trans hu)).trans_eq ?_)
  · rw [Real.rpow_add hx, Real.rpow_one, Nat.cast_mul, motion]
    exact le_of_eq (by ring)
  · unfold bound
    ring

theorem ratio (hr : 0 < r) (z : ℕ) :
    ((3*r:ℕ):ℝ)/((z*(3*r):ℕ):ℝ) = 1/(z:ℝ) := by
  rw [Nat.cast_mul z]
  simpa only [one_mul] using mul_div_mul_right (1:ℝ) (z:ℝ) (by positivity : ((3*r:ℕ):ℝ) ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
