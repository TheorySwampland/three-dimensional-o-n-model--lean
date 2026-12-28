module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent scales of the actual report mesh

The two lattice spacings differ by at most a factor two. Each local
reading fits in twice the common support radius used for the transfer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

/-- The exponents of the report table and of its final stretched exponential. -/
structure Parameters (α κ : ℝ) : Prop where
  alpha : 0 < α
  alpha_le : α ≤ 1
  kappa : 0 < κ
  kappa_lt : κ < 1

variable {α κ : ℝ}

theorem Parameters.length (hp : Parameters α κ) :
    Tendsto (fun n : ℕ => n * reportScale α κ n) atTop atTop := by
  refine tendsto_reportScale_length hp.alpha hp.kappa ?_
  have ht := mul_le_mul_of_nonneg_left hp.kappa_lt.le hp.alpha.le
  linarith only [hp.alpha_le, ht]

theorem reportScale_le_one (α κ : ℝ) (n : ℕ) : reportScale α κ n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The two radii and their actual mesh fractions, before rounding the support. -/
structure Adjacent (h : ℕ → ℝ) (n m : ℕ) : Prop where
  positive : 0 < n
  le : n ≤ m
  twice : m ≤ 2 * n
  fine : 0 < h m
  coarse : h n ≤ 1
  decrease : h m ≤ h n
  close : h n ≤ 2 * h m

theorem Parameters.adjacent (hp : Parameters α κ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      Adjacent (reportScale α κ) n m := by
  have hs := slow hp.alpha hp.alpha_le hp.kappa hp.kappa_lt
  filter_upwards [eventually_gt_atTop 0, hs 1 2 one_pos (by norm_num) (1 / 2) (by norm_num)]
    with n hn h m hm hm'
  refine ⟨hn, hm, hm', reportScale_pos .., reportScale_le_one ..,
    decreasing hp.alpha hp.kappa hn hm, ?_⟩
  have hh := (abs_lt.mp (h m (by rw [one_mul]; exact_mod_cast hm) (by exact_mod_cast hm'))).1
  have hl : 1 / 2 < reportScale α κ m / reportScale α κ n := by linarith only [hh]
  linarith only [(lt_div_iff₀ (reportScale_pos α κ n)).mp hl]

variable {h : ℕ → ℝ} {n m : ℕ} {A C : ℝ}

theorem depth_one (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    1 ≤ depth A t := by
  apply Real.one_le_rpow _ hA
  exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ht).mpr hu))

theorem Adjacent.length_left (ha : Adjacent h n m) : length h n ≤ 2 * length h m := by
  have hn : (n : ℝ) ≤ m := by exact_mod_cast ha.le
  unfold length
  rw [mul_left_comm]
  exact mul_le_mul hn ha.close (ha.fine.le.trans ha.decrease) (Nat.cast_nonneg _)

theorem Adjacent.length_right (ha : Adjacent h n m) : length h m ≤ 2 * length h n := by
  have hm : (m : ℝ) ≤ 2 * n := by exact_mod_cast ha.twice
  unfold length
  rw [← mul_assoc]
  exact mul_le_mul hm ha.decrease ha.fine.le (by positivity)

theorem Adjacent.depth_le (ha : Adjacent h n m) (hA : 0 ≤ A) :
    depth A (h n) ≤ depth A (h m) := by
  have ht := ha.fine.trans_le ha.decrease
  apply Real.rpow_le_rpow _ _ hA
  · exact add_nonneg zero_le_one (Real.log_nonneg ((one_le_div ht).mpr ha.coarse))
  · exact add_le_add_right (Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le ha.fine ha.decrease)) _

theorem Adjacent.radius_le (ha : Adjacent h n m) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    reportRadius h C A n ≤ 2 * reportRadius h C A m := by
  have hl : 0 ≤ depth A (h n) :=
    zero_le_one.trans (depth_one hA (ha.fine.trans_le ha.decrease) ha.coarse)
  have ht : 0 ≤ length h m := mul_nonneg (Nat.cast_nonneg _) ha.fine.le
  have hmn := mul_le_mul (mul_le_mul_of_nonneg_left ha.length_left hC)
    (ha.depth_le hA) hl (by positivity)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine hmn.trans ?_
  rw [mul_left_comm C 2, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
