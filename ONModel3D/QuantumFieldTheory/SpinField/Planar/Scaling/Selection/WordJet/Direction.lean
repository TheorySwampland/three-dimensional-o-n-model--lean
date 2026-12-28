module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Leg
public import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two gradings for a change of actual base point. The outer grading
belongs to the original variable and the inner one to the displacement
of the test direction at the new point. Truncation always occurs in the
outer grading first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

abbrev Direction := PowerSeries ℝ

abbrev Shift := PowerSeries Direction

/-- Collect the homogeneous terms before reading the outer truncation.
Mathlib's change-of-origin coefficients are used individually, even for
a formal series whose radius vanishes. -/
def along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E ℝ) (x v : E) : Shift :=
  PowerSeries.mk fun d => PowerSeries.mk fun k =>
    if k ≤ d then p.changeOriginSeries k (d-k) (fun _ => x) (fun _ => v) else 0

theorem along_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E ℝ) (x v : E) (k m : ℕ) :
    coeff k (read m (along p x v)) =
      (p.changeOriginSeries k).partialSum (m+1-k) x (fun _ => v) := by
  simp only [read, along, map_sum, coeff_mk, FormalMultilinearSeries.partialSum,
    sum_apply]
  rw [← sum_filter]
  have he : (range (m+1)).filter (fun d => k ≤ d) = Ico k (m+1) := by
    ext j
    simp [and_comm]
  rw [he, sum_Ico_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]

/-- The weighted finite-jet seminorm at the new base point. -/
abbrev testNorm (k : ℕ) (a : ℝ) := radius realNorm k a

theorem test_one (k : ℕ) (a : ℝ) : testNorm k a 1 = 1 := by simp [testNorm]

theorem test_double (k : ℕ) (a : ℝ) (v : Direction) :
    testNorm k a (v + v) = 2 * testNorm k a v := by
  rw [testNorm, radius_eq, radius_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, realNorm_eq, realNorm_eq, ← two_mul, abs_mul, abs_of_pos
    (by norm_num : (0:ℝ) < 2), mul_assoc]

/-- This observation recovers the chosen coefficient at cost a⁻ᵏ. -/
def observe (k : ℕ) (a : ℝ) : Direction →+ ℝ where
  toFun v := a^k * coeff k v
  map_zero' := by simp
  map_add' := by intros; rw [map_add, mul_add]

theorem observe_bound (k : ℕ) (a : ℝ) (v : Direction) :
    |observe k a v| ≤ testNorm k a v := by
  change |a^k * coeff k v| ≤ _
  rw [abs_mul, abs_pow, mul_comm]
  simpa only [realNorm_eq] using coeff_le_radius realNorm k a (le_refl k) v

theorem test_constant (k : ℕ) (a : ℝ) (v : Direction) :
    |coeff 0 v| ≤ testNorm k a v := by
  simpa only [realNorm_eq, pow_zero, mul_one] using
    coeff_le_radius realNorm k a (Nat.zero_le k) v

/-- Uniform positive-degree bound at a small test radius. -/
theorem test_positive {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (k : ℕ) (v : Direction) :
    testNorm k a (v - C (coeff 0 v)) ≤ a * testNorm k 1 v := by
  rw [testNorm, radius_eq, radius_eq, sum_range_succ', sum_range_succ', abs_of_nonneg ha]
  simp only [map_sub, coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_self, map_zero,
    add_zero, sub_zero, pow_zero, mul_one, abs_one, one_pow]
  rw [mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (mul_nonneg ha (apply_nonneg _ _))
  rw [mul_comm a, pow_succ]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left ha (pow_le_one₀ ha hu)) (apply_nonneg _ _)

theorem test_scale (k : ℕ) (a b : ℝ) (v : Direction) :
    testNorm k a (C b * v) = |b| * testNorm k a v := by
  simp only [testNorm, radius_eq, realNorm_eq, coeff_C_mul, abs_mul, mul_sum, mul_assoc]

theorem unit_bounds {R : Type*} [CommRing R] {N : RingSeminorm R} {r : ℝ} {m : ℕ}
    {v : PowerSeries R} (hN : N 1 = 1) (hr : 1 ≤ r)
    (hv : coeff 0 v = 1) (h : radius N m (r^2) v ≤ r/16) :
    radius N m r v ≤ 2 ∧ N (1 - read m v) ≤ 1/16 ∧ N (1 - read m (v*v)) ≤ 3/16 := by
  have hpos := zero_lt_one.trans_le hr
  have h₁ := (positive_radius N hr m v).trans (div_le_div_of_nonneg_right h hpos.le)
  rw [hv, map_one, show r/16/r = 1/16 from (div_eq_iff hpos.ne').mpr (by ring)] at h₁
  have h₂ : radius N m r v ≤ 2 := by
    have ht := sub_add_bound (radius N m r) v 1
    rw [radius_one, hN] at ht
    linarith only [ht, h₁]
  have h₃ : radius N m r (v+1) ≤ 3 := by
    refine (map_add_le_add _ _ _).trans ?_
    rw [radius_one, hN]
    linarith only [h₂]
  refine ⟨h₂, ?_, ?_⟩
  · have ht := (read_le_radius N m hr _).trans h₁
    rw [read_sub, read_one] at ht
    rwa [← neg_sub, map_neg_eq_map]
  · have ht := (read_le_radius N m hr _).trans
      ((map_mul_le_mul _ _ _).trans (mul_le_mul h₁ h₃ (apply_nonneg _ _) (by norm_num)))
    rw [show (v-1)*(v+1) = v*v-1 by ring, read_sub, read_one] at ht
    rw [← neg_sub, map_neg_eq_map]
    exact ht.trans_eq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
