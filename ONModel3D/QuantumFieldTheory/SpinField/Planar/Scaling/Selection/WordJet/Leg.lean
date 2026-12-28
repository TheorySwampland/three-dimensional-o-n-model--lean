module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single stationary prediction compared with a high-order moving
one. Both the original marginal and the reference root have constant
coefficient one after division by their own real units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

variable {m : ℕ} {r A δ : ℝ}

/-- Use the same finite-series seminorms for scalars and for tests in
the additional direction. -/
abbrev realNorm : RingSeminorm ℝ := normRingSeminorm ℝ

@[simp] theorem realNorm_eq (x : ℝ) : realNorm x = |x| := Real.norm_eq_abs _

theorem positive_sum {R : Type*} [CommRing R] (N : RingSeminorm R) (hr : 1 ≤ r)
    (m : ℕ) (f : PowerSeries R) :
    (∑ d ∈ range m, N (coeff (d+1) f)) ≤ radius N m r f := by
  rw [radius_eq, sum_range_succ', pow_zero, mul_one]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (apply_nonneg _ _)
  exact le_mul_of_one_le_right (apply_nonneg _ _) (one_le_pow₀ (hr.trans (le_abs_self r)))

/-- Passing to a smaller dilation gives a full extra inverse radius on
all nonconstant terms together. -/
theorem positive_radius {R : Type*} [CommRing R] (N : RingSeminorm R) (hr : 1 ≤ r)
    (m : ℕ) (f : PowerSeries R) :
    radius N m r (f - C (coeff 0 f)) ≤ radius N m (r^2) f / r := by
  have hr' := zero_lt_one.trans_le hr
  rw [le_div_iff₀ hr', radius_eq, radius_eq, sum_range_succ', sum_range_succ',
    abs_of_pos hr', abs_of_nonneg (sq_nonneg r)]
  simp only [map_sub, coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_self,
    map_zero, add_zero, sub_zero, pow_zero, mul_one]
  rw [sum_mul]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (apply_nonneg _ _)
  rw [mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (apply_nonneg _ _)

theorem read_center {f : PowerSeries ℝ} (hr : 1 ≤ r)
    (hf : radius realNorm m (r^2) f ≤ A) :
    |read m f - coeff 0 f| ≤ A / r := by
  have h := (read_le_radius realNorm m hr _).trans
    ((positive_radius realNorm hr m f).trans (div_le_div_of_nonneg_right hf (zero_le_one.trans hr)))
  simpa only [realNorm_eq, read_sub, read_C] using h

theorem radius_center {f : PowerSeries ℝ} (hr : 1 ≤ r)
    (hf : radius realNorm m (r^2) f ≤ A) :
    radius realNorm m r f ≤ |coeff 0 f| + A / r := by
  have h := (sub_add_bound (radius realNorm m r) f (C (coeff 0 f))).trans
    (add_le_add ((positive_radius realNorm hr m f).trans
      (div_le_div_of_nonneg_right hf (zero_le_one.trans hr))) le_rfl)
  simpa only [radius_C, realNorm_eq, add_comm] using h

/-- A conditioned leg in the units of one real base point. The three
unconditioned inputs are d, u² and d u f, and D, U² and D U F. -/
structure Leg where
  d : PowerSeries ℝ
  u : PowerSeries ℝ
  f : PowerSeries ℝ
  D : ℝ
  U : ℝ
  F : ℝ
  marginal : coeff 0 d = 1
  root : coeff 0 u = 1
  branch : 0 ≤ U

namespace Leg

/-- Only linear observations of the underlying joint and marginal
tables enter the discrepancy. -/
def discrepancy (m : ℕ) (v : Leg) : ℝ :=
  |v.D - read m v.d| + |v.U * v.U - read m (v.u*v.u)| +
    |v.D * v.U * v.F - read m (v.d*v.u*v.f)|

theorem discrepancy_nonneg (m : ℕ) (v : Leg) : 0 ≤ v.discrepancy m := by
  unfold discrepancy
  positivity

/-- The event cutoff controls a sum, so taking a word never multiplies
the large norms of individual positive coefficients. -/
def size (m : ℕ) (r : ℝ) (v : Leg) : ℝ :=
  16 * (radius realNorm m (r^2) v.d + radius realNorm m (r^2) v.u +
    radius realNorm m (r^2) v.f)

theorem size_nonneg (m : ℕ) (r : ℝ) (v : Leg) : 0 ≤ v.size m r :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    (apply_nonneg _ _))

theorem size_f {v : Leg} (hv : v.size m r ≤ A) :
    radius realNorm m (r^2) v.f ≤ A := by
  unfold size at hv
  linarith only [hv, apply_nonneg (radius realNorm m (r^2)) v.f,
    apply_nonneg (radius realNorm m (r^2)) v.d, apply_nonneg (radius realNorm m (r^2)) v.u]

theorem regular {v : Leg} (hr : 1 ≤ r) (hv : v.size m r ≤ r) :
    radius realNorm m r v.d ≤ 2 ∧ radius realNorm m r v.u ≤ 2 ∧
    radius realNorm m r v.f ≤ |coeff 0 v.f| + 1 ∧
    |read m v.d - 1| ≤ 1/16 ∧ |read m v.u - 1| ≤ 1/16 ∧
    |read m (v.u*v.u) - 1| ≤ 3/16 := by
  unfold size at hv
  have hd := apply_nonneg (radius realNorm m (r^2)) v.d
  have hu := apply_nonneg (radius realNorm m (r^2)) v.u
  have hf := apply_nonneg (radius realNorm m (r^2)) v.f
  have h₁ : radius realNorm m (r^2) v.d ≤ r/16 := by linarith only [hd, hu, hf, hv]
  have h₂ : radius realNorm m (r^2) v.u ≤ r/16 := by linarith only [hd, hu, hf, hv]
  have h₃ : radius realNorm m (r^2) v.f ≤ r/16 := by linarith only [hd, hu, hf, hv]
  have he : r/16/r = 1/16 := (div_eq_iff (zero_lt_one.trans_le hr).ne').mpr (by ring)
  have h₄ := radius_center hr h₁
  have h₅ := radius_center hr h₂
  have h₆ := radius_center hr h₃
  have h₇ := read_center hr h₁
  have h₈ := read_center hr h₂
  rw [v.marginal, abs_one, he] at h₄
  rw [v.root, abs_one, he] at h₅
  rw [v.marginal, he] at h₇
  rw [v.root, he] at h₈
  rw [he] at h₆
  have hu' : radius realNorm m r v.u ≤ 2 := h₅.trans (by norm_num)
  refine ⟨h₄.trans (by norm_num), hu', h₆.trans (by linarith), h₇, h₈, ?_⟩
  have h₉ := (positive_radius realNorm hr m v.u).trans
    (div_le_div_of_nonneg_right h₂ (zero_le_one.trans hr))
  rw [v.root, map_one, he] at h₉
  have hs : radius realNorm m r (v.u + 1) ≤ 3 := by
    refine (map_add_le_add _ _ _).trans ?_
    rw [radius_one, realNorm_eq, abs_one]
    linarith only [hu']
  have ht := (read_le_radius realNorm m hr _).trans
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h₉ hs (apply_nonneg _ _) (by norm_num)))
  rw [show (v.u - 1)*(v.u + 1) = v.u * v.u - 1 by ring, read_sub, read_one, realNorm_eq] at ht
  exact ht.trans_eq (by norm_num)

/-- Good-event replacement from raw discrepancies only. In particular
the reference root is chosen by its sign, without any lower bound for
the other real base beyond what follows from the input errors. -/
theorem compare {v : Leg} (hr : 1 ≤ r) (hδ : (r⁻¹)^(m+1) ≤ δ) (hδ' : δ ≤ 1/16)
    (hv : v.size m r ≤ r) (he : v.discrepancy m ≤ δ) :
    |v.F - read m v.f| ≤ 84 * δ * r := by
  obtain ⟨hd, hu, _, h₁, h₂, h₃⟩ := regular hr hv
  unfold discrepancy at he
  have hm : |v.D - read m v.d| ≤ δ := by
    linarith only [he, abs_nonneg (v.U * v.U - read m (v.u*v.u)),
      abs_nonneg (v.D * v.U * v.F - read m (v.d*v.u*v.f))]
  have hs : |v.U * v.U - read m (v.u*v.u)| ≤ δ := by
    linarith only [he, abs_nonneg (v.D - read m v.d),
      abs_nonneg (v.D * v.U * v.F - read m (v.d*v.u*v.f))]
  have hn : |v.D * v.U * v.F - read m (v.d*v.u*v.f)| ≤ δ := by
    linarith only [he, abs_nonneg (v.D - read m v.d),
      abs_nonneg (v.U * v.U - read m (v.u*v.u))]
  have hD : |1 - v.D| ≤ 1/2 := by
    rw [abs_sub_comm]
    exact (abs_sub_le _ (read m v.d) _).trans ((add_le_add hm h₁).trans (by linarith only [hδ']))
  have hU : |1 - v.U| ≤ 1/2 := by
    have h : |v.U * v.U - 1| ≤ 1/2 := (abs_sub_le _ (read m (v.u*v.u)) _).trans
      ((add_le_add hs h₃).trans (by linarith only [hδ']))
    rw [show v.U * v.U - 1 = (v.U - 1) * (v.U + 1) by ring, abs_mul] at h
    rw [abs_sub_comm]
    exact (le_mul_of_one_le_right (abs_nonneg _)
      ((le_add_of_nonneg_left v.branch).trans (le_abs_self _))).trans h
  have hf : radius realNorm m r v.f ≤ r := by
    calc
      _ ≤ radius realNorm m (r^2) v.f := by
        rw [radius_eq, radius_eq, abs_of_nonneg (zero_le_one.trans hr), abs_of_nonneg (sq_nonneg r)]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hr) (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)) i)
          (apply_nonneg _ _)
      _ ≤ _ := size_f hv
  rw [abs_sub_comm] at h₂
  exact conditional_error (N := realNorm) (by simp) (fun x => by
    simp only [realNorm_eq, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)])
    hr hδ hr hd hu hf hD hU (h₂.trans (by norm_num)) hm hs hn

end Leg
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
