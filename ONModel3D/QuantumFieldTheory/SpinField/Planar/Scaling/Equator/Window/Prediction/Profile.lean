module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common envelope controls the magnetic normalization and the fourth-power lattice sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open Finset StatisticalMechanics.PhaseDiagram
open NonGaussian.Charge.Tail (radius)

/-- The profile is measured on closed cubes, so the scale at the origin is one. -/
structure Profile (G : ℕ → ℝ) (C ν : ℝ) : Prop where
  one : 1 ≤ C
  lower : 1/2 ≤ ν
  upper : ν < 3/4
  initial : 1 ≤ G 0
  pos : ∀ t, 0 < G t
  power : ∀ {s t : ℕ}, s ≤ t → G s ≤ C * (((t:ℝ)+1)/(s+1))^ν * G t

namespace Profile

variable {G : ℕ → ℝ} {C ν : ℝ} {s t : ℕ}

theorem compare (h : Profile G C ν) (hst : s ≤ t)
    {m n : ℕ} (hn : ν * m ≤ n) :
    G s ^ m ≤ C^m * (((t:ℝ)+1)/(s+1))^n * G t^m := by
  have hd : 1 ≤ ((t:ℝ)+1)/(s+1) := (one_le_div (by positivity)).mpr
    (add_le_add (Nat.cast_le.mpr hst) le_rfl)
  have hC := zero_lt_one.trans_le h.one
  have hh := pow_le_pow_left₀ (h.pos s).le (h.power hst) m
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity)] at hh
  have hu := Real.rpow_le_rpow_of_exponent_le hd hn
  rw [Real.rpow_natCast] at hu
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (pow_nonneg (h.pos t).le _))

theorem sixteen (h : Profile G C ν) (hst : s ≤ t) :
    G s ^ 16 ≤ C^16 * (((t:ℝ)+1)/(s+1))^12 * G t^16 :=
  h.compare hst (by push_cast; linarith only [h.upper])

theorem scale (h : Profile G C ν) (hst : s ≤ t) :
    ((s:ℝ)+1)^3 * G s^2 ≤
      C^2 * (((s:ℝ)+1)/(t+1)) * (((t:ℝ)+1)^3 * G t^2) := by
  have ht := h.compare hst (m := 2) (n := 2) (by push_cast; linarith only [h.upper])
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((s:ℝ)+1)^3)).trans_eq ?_
  field_simp

theorem growth (h : Profile G C ν) (hst : s ≤ t) :
    ((s:ℝ)+1)^3 * G s^2 ≤ C^2 * (((t:ℝ)+1)^3 * G t^2) := by
  have hd : ((s:ℝ)+1)/(t+1) ≤ 1 := (div_le_one (by positivity)).mpr
    (add_le_add (Nat.cast_le.mpr hst) le_rfl)
  exact (h.scale hst).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) hd) (by positivity))

theorem fixed (h : Profile G C ν) (hst : s ≤ t) {m : ℕ}
    (hm : t < m*(s+1)) : G s ≤ C * m * G t := by
  have hu : ((t:ℝ)+1) ≤ m*(s+1 : ℝ) := by exact_mod_cast (show t+1 ≤ m*(s+1) from hm)
  have ht := h.compare hst (m := 1) (n := 1) (by push_cast; linarith only [h.upper])
  simp only [pow_one] at ht
  have hC := zero_lt_one.trans_le h.one
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hu) hC.le) (h.pos t).le)

theorem half (h : Profile G C ν) (t : ℕ) : 2 * G (t/2) ≤ (4*C) * G t := by
  have hu := h.fixed (s := t/2) (t := t) (m := 2) (by omega) (by omega)
  push_cast at hu
  linarith only [hu]

theorem floor (h : Profile G C ν) (t : ℕ) : 1 ≤ C^4 * ((t:ℝ)+1)^3 * G t^4 := by
  have ht := h.compare (Nat.zero_le t) (m := 4) (n := 3) (by push_cast; linarith only [h.upper])
  simpa using (one_le_pow₀ h.initial).trans ht

def sumCost (C ν : ℝ) := 26 * ((C*4)*C)^4 / (3-4*ν)

theorem sumCost_pos (h : Profile G C ν) : 0 < sumCost C ν := by
  have hc := zero_lt_one.trans_le h.one
  have hu : 0 < 3-4*ν := by linarith only [h.upper]
  unfold sumCost
  positivity

private theorem row (h : Profile G C ν) (hst : s ≤ t) :
    (1+(s:ℝ))^2 * G (s/4)^4 ≤
      (((C*4)*C)^4 * ((t:ℝ)+1)^(4*ν) * G t^4) * ((s:ℝ)+1)^(-(4*ν-2)) := by
  have hc := zero_lt_one.trans_le h.one
  have hs := h.fixed (s := s/4) (t := s) (m := 4) (by omega) (by omega)
  push_cast at hs
  have hg := hs.trans (mul_le_mul_of_nonneg_left (h.power hst) (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.pos _).le hg 4)
    (sq_nonneg _)).trans_eq ?_
  have hp : 0 < (s:ℝ)+1 := by positivity
  rw [add_comm (1:ℝ), mul_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  rw [Real.div_rpow (by positivity) hp.le]
  have he : ((s:ℝ)+1)^(-(4*ν-2)) = ((s:ℝ)+1)^2 / ((s:ℝ)+1)^(4*ν) := by
    rw [neg_sub, Real.rpow_sub hp, Real.rpow_two]
  rw [he]
  push_cast
  rw [mul_comm ν 4]
  ring

/-- The fourth power is summable up to the magnetic volume factor.
The strict upper exponent is used exactly in this estimate. -/
theorem lattice_sum (h : Profile G C ν) (t : ℕ) :
    ∑ z ∈ box t, G (radius z / 4)^4 ≤ sumCost C ν * ((t:ℝ)+1)^3 * G t^4 := by
  have hs := Decay.Deficit.Table.Position.sum_rpow_le (α := 4*ν-2)
    (by linarith only [h.lower]) (by linarith only [h.upper]) (t+1)
  rw [show 1-(4*ν-2) = 3-4*ν by ring,Nat.cast_add,Nat.cast_one] at hs
  refine (Decay.Far.box_radial (g := fun r => G (r/4)^4) (by intro; positivity) t).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := range (t+1))
    (fun r hr => h.row (Nat.le_of_lt_succ (mem_range.mp hr)))) (by norm_num : (0:ℝ) ≤ 26)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
    (by norm_num : (0:ℝ) ≤ 26)).trans_eq ?_
  have he : ((t:ℝ)+1)^(4*ν) * ((t:ℝ)+1)^(3-4*ν) = ((t:ℝ)+1)^3 := by
    rw [← Real.rpow_add (by positivity), show 4*ν + (3-4*ν) = 3 by ring, Real.rpow_ofNat]
  unfold sumCost
  rw [← he]
  ring

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
