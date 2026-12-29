module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Series
public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two modular groups with opposite iterated velocities at one vector. If
the vector has a finite norm at a small imaginary time for both groups,
then the odd moments cancel in the sum of the two exponential series. The
even moments are therefore bounded and the two orbits agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Diamond.Domain
open Complex Filter Finset
open scoped InnerProductSpace Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S S' : StandardSubspace E} {v : ℕ → E} {x y : E} {B s : ℝ}

theorem derivative_at (h : HasDerivAt (fun t => motion S t x) y 0) (t : ℝ) :
    HasDerivAt (fun u => motion S u x) (motion S t y) t := by
  have hm : x ∈ (group S).generatorDomain := mem_generatorDomain_of_hasDerivAt _ h
  have hy : y = I • energy (group S) x := h.unique (hasDerivAt_energy (group S) hm)
  rw [hy, map_smul]
  exact hasDerivAt_energy_at (group S) hm t

/-- The iterated velocities of a modular orbit at time zero. -/
def Iterates (S : StandardSubspace E) (v : ℕ → E) : Prop :=
  ∀ j, HasDerivAt (fun t => motion S t (v j)) (v (j+1)) 0

/-- The moments of the generator in the state of the first vector. -/
def moment (v : ℕ → E) (j : ℕ) : ℝ := ((-I)^j * ⟪v 0, v j⟫_ℂ).re

namespace Iterates

theorem low (h : Iterates S v) (n j : ℕ) :
    UniqueCFT.Modular.low S n (v j) = Complex.I ^ j •
      ((generator S n)^j : E →L[ℂ] E) (UniqueCFT.Modular.low S n (v 0)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [derivative_low (h j) n, ih, map_smul, smul_smul, ← pow_succ', pow_succ' (generator S n),
      mul_apply_eq_comp]

private theorem power (h : Iterates S v) (n j : ℕ) :
    ((generator S n)^j : E →L[ℂ] E) (UniqueCFT.Modular.low S n (v 0)) =
      (-I)^j • UniqueCFT.Modular.low S n (v j) := by
  rw [h.low n j, smul_smul, ← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow, one_smul]

private theorem limit (h : Iterates S v) (j : ℕ) :
    Tendsto (fun n => (⟪UniqueCFT.Modular.low S n (v 0),
      ((generator S n)^j : E →L[ℂ] E) (UniqueCFT.Modular.low S n (v 0))⟫_ℂ).re) atTop
        (𝓝 (moment v j)) := by
  simp only [h.power, inner_smul_right]
  exact (continuous_re.tendsto _).comp
    (((low_tendsto S (v 0)).inner (𝕜 := ℂ) (low_tendsto S (v j))).const_mul _)

theorem even (h : Iterates S v) (i : ℕ) : moment v (2*i) = ‖v i‖^2 := by
  refine tendsto_nhds_unique (h.limit (2*i)) ((((low_tendsto S (v i)).norm).pow 2).congr fun n => ?_)
  have ha := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    ((generator_selfAdjoint S n).pow i)).apply_clm
  rw [two_mul, pow_add, mul_apply_eq_comp, ← ha, h.power, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, map_pow, map_neg, conj_I, neg_neg, ← mul_pow,
    mul_neg, I_mul_I, neg_neg, one_pow, one_mul]
  rfl

theorem series (h : Iterates S v) (hb : ∀ n, ‖smooth S n (s * I) (v 0)‖ ≤ B) (k : ℕ) :
    ∑ j ∈ range (2*k), (-(2*s))^j / j ! * moment v j ≤ B^2 := by
  refine le_of_tendsto' (tendsto_finsetSum _ fun j _ => (h.limit j).const_mul _) fun n =>
    (window_series S (v 0) n k s).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (hb n) 2

/-- The odd moments of the two groups cancel, so the even ones are bounded. -/
theorem bound (h : Iterates S v) (h' : Iterates S' fun j => (-1:ℂ)^j • v j)
    (hb : ∀ n, ‖smooth S n (s * I) (v 0)‖ ≤ B) (hb' : ∀ n, ‖smooth S' n (s * I) (v 0)‖ ≤ B)
    (i : ℕ) : (2*s)^(2*i) / (2*i)! * ‖v i‖^2 ≤ B^2 := by
  have he (j : ℕ) : moment (fun j => (-1:ℂ)^j • v j) j = (-1)^j * moment v j := by
    simp only [moment, pow_zero, one_smul, inner_smul_right]
    rw [mul_left_comm, show (-1:ℂ)^j = (((-1:ℝ)^j : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  have h₁ := h.series hb (i+1)
  have h₂ := h'.series (B := B) (s := s) (by simpa using hb') (i+1)
  have hp (j : ℕ) : 0 ≤ (-(2*s))^j / j ! * moment v j +
      (-(2*s))^j / j ! * moment (fun j => (-1:ℂ)^j • v j) j := by
    rw [he]
    rcases j.even_or_odd' with ⟨l, rfl | rfl⟩
    · rw [h.even, pow_mul (-1:ℝ)]
      have : 0 ≤ (-(2*s))^(2*l) := by rw [pow_mul]; positivity
      have hn : (-1:ℝ)^2 = 1 := by norm_num
      rw [hn, one_pow, one_mul]
      positivity
    · rw [pow_succ (-1:ℝ), pow_mul]
      norm_num
  have hl := single_le_sum (s := range (2*(i+1))) (fun j _ => hp j)
    (mem_range.mpr (show 2*i < 2*(i+1) by omega))
  rw [sum_add_distrib, he, h.even, pow_mul (-1:ℝ), show (-1:ℝ)^2 = 1 by norm_num, one_pow,
    one_mul, show (-(2*s))^(2*i) = (2*s)^(2*i) by rw [pow_mul, neg_sq, ← pow_mul]] at hl
  linarith

theorem factorial (hs : 0 ≤ s) (h : Iterates S v) (h' : Iterates S' fun j => (-1:ℂ)^j • v j)
    (hb : ∀ n, ‖smooth S n (s * I) (v 0)‖ ≤ B) (hb' : ∀ n, ‖smooth S' n (s * I) (v 0)‖ ≤ B)
    (i : ℕ) : ‖v i‖ * s^i ≤ B * i ! := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hf : ((2*i)! : ℝ) ≤ 4^i * (i ! * i !) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2*i by omega)
    rw [show 2*i-i = i by omega, ← Nat.centralBinom_eq_two_mul_choose, mul_assoc] at hc
    rw [← hc]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.centralBinom_le_four_pow i)
      (by positivity)
  have hm := h.bound h' hb hb' i
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hm
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have h₂ := hm.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg B))
  have h4 : (0:ℝ) < 4^i := by positivity
  apply le_of_mul_le_mul_left _ h4
  calc
    4^i * (‖v i‖ * s^i)^2 = (2*s)^(2*i) * ‖v i‖^2 := by
      rw [pow_mul (2*s), mul_pow 2 s, mul_pow, show (2:ℝ)^2 = 4 by norm_num]; ring
    _ ≤ _ := h₂.trans_eq (by ring)

private theorem difference (h : Iterates S v) (h' : Iterates S' fun j => (-1:ℂ)^j • v j)
    (i : ℕ) (t : ℝ) : HasDerivAt (fun u => motion S u (v i) - motion S' (-u) (v i))
      (motion S t (v (i+1)) - motion S' (-t) (v (i+1))) t := by
  have h₁ : HasDerivAt (fun u => motion S' u (v i)) (-(v (i+1))) 0 := by
    have hd := (h' i).const_smul ((-1:ℂ)^i)
    have hn : (-1:ℂ)^i * (-1)^i = 1 := by rw [← mul_pow]; norm_num
    simpa only [Pi.smul_def, map_smul, smul_smul, pow_succ, ← mul_assoc, hn, one_mul, one_smul,
      neg_smul] using hd
  have h₂ := (derivative_at h₁ (-t)).scomp t (hasDerivAt_neg t)
  rw [map_neg, neg_smul, one_smul, neg_neg] at h₂
  exact (derivative_at (h i) t).sub h₂

private theorem remainder (h : Iterates S v) (h' : Iterates S' fun j => (-1:ℂ)^j • v j)
    (m i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖motion S r (v i) - motion S' (-r) (v i)‖ ≤ 2 * ‖v (i+m)‖ * (r^m / m !) := by
  induction m generalizing i r with
  | zero =>
    refine (norm_sub_le _ _).trans_eq ?_
    rw [(motion S r).norm_map, (motion S' (-r)).norm_map]
    simp
    ring
  | succ m ih =>
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (B := fun u => 2 * ‖v (i+(m+1))‖ * (u^(m+1) / (m+1)!))
      (B' := fun u => 2 * ‖v (i+(m+1))‖ * (u^m / m !))
      (fun u _ => (h.difference h' i u).continuousAt.continuousWithinAt)
      (fun u _ => (h.difference h' i u).hasDerivWithinAt) ?_ (fun u => ?_) (fun u hu => ?_)
      (Set.right_mem_Icc.mpr hr)
    · simp [motion_zero]
    · refine (((hasDerivAt_pow (m+1) u).div_const _).const_mul _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have : ((m:ℝ)+1) ≠ 0 := by positivity
      field_simp
    · have hh := ih (i+1) hu.1
      rwa [show i+1+m = i+(m+1) by omega] at hh

/-- The two orbits agree below the common imaginary time. -/
theorem agree (h : Iterates S v) (h' : Iterates S' fun j => (-1:ℂ)^j • v j)
    (hb : ∀ n, ‖smooth S n (s * I) (v 0)‖ ≤ B) (hb' : ∀ n, ‖smooth S' n (s * I) (v 0)‖ ≤ B)
    {r : ℝ} (hr : 0 ≤ r) (hs : r < s) : motion S r (v 0) = motion S' (-r) (v 0) := by
  have hp : 0 < s := hr.trans_lt hs
  have hq : r/s < 1 := (div_lt_one hp).mpr hs
  have ht : Tendsto (fun m : ℕ => 2*B*(r/s)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul (2*B)
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' ht fun m => ?_))
  have hm := h.remainder h' m 0 hr
  rw [zero_add] at hm
  refine hm.trans ?_
  have hf := h.factorial hp.le h' hb hb' m
  rw [div_pow, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    ‖v m‖ * r^m * s^m = (‖v m‖ * s^m) * r^m := by ring
    _ ≤ (B * m !) * r^m := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = B * r^m * m ! := by ring

end Iterates
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
end
