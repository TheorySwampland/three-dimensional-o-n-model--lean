module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Peak

/-!
# From detection to power transfer

The small parameter used in the mirror estimate depends only on the
position of the shell as a fraction of the maximizing radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
open scoped Topology


open Construction (PredictionComparison)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : ℝ}

namespace Peak

variable {K n r : ℕ} {X : Observable} {u : ℝ}

/-- Every interior shell at radius `⌊u n⌋` is eventually in the comparison range. -/
theorem slice (h : Peak ν p K n r X) (hp : 0 ≤ p) (hu : 0 < u) (hu' : u ≤ 1)
    (hK : 2 ≤ u * K) :
    prediction X ⌊u * n⌋₊ ≤ (2 / u) ^ p ∧
      K * mirror ν X ⌊u * n⌋₊ ≤ (2 / u) ^ p := by
  let t := ⌊u * n⌋₊
  have hlow : 2 * r ≤ t := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg r)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.large) hu.le
  have hhigh : t ≤ n := by
    exact_mod_cast ((Nat.floor_le (show 0 ≤ u * n by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) hu'))
  have ht : 0 < t := by have := h.pos; omega
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hh : (n : ℝ) ≤ 2 / u * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm (n : ℝ)]
    change u * n ≤ 2 * ⌊u * n⌋₊
    linarith only [Nat.lt_floor_add_one (u * n), show (1 : ℝ) ≤ ⌊u * n⌋₊ from ht']
  have hh' := Real.rpow_le_rpow (Nat.cast_nonneg _) hh hp
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), mul_comm] at hh'
  have ha := Real.rpow_pos_of_pos (show 0 < (t : ℝ) by positivity) p
  constructor
  · exact le_of_mul_le_mul_left ((h.envelope t (by omega) hhigh).trans hh') ha
  · have hs := h.small t hlow hhigh
    rw [mul_left_comm] at hs
    exact le_of_mul_le_mul_left (hs.trans hh') ha

end Peak

/-- Uniform power transfer follows from single-mirror detection and
comparison between the wall predictions in nested free boxes. -/
theorem Detects.transfers (h : Detects ν) (hcomp : PredictionComparison IsBoundedObservable)
    (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧ Transfers ν p C := by
  by_contra hf
  choose n r X hX using fun j : ℕ =>
    peak_of_failure hp hcomp hf (Nat.succ_pos j)
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro j
    exact (Nat.le_succ j).trans (le_trans (Nat.le_mul_of_pos_right _ (hX j).pos) (hX j).large)
  have he (u : ℝ) (hu : 0 < u) : ∀ᶠ j : ℕ in atTop, 2 ≤ u * (↑(j + 1) : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / u)
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [mul_comm, ← div_le_iff₀ hu]
    exact hm.le.trans (by exact_mod_cast hj.trans (Nat.le_succ _))
  have hz : Tendsto (fun j => prediction (X j) (n j)) atTop (𝓝 0) := by
    refine h n r X hn (fun j => (hX j).localBound) (fun j => (hX j).support) ?_ ?_ ?_
    · intro k
      filter_upwards [eventually_ge_atTop k] with j hj using
        le_trans (Nat.mul_le_mul_right (r j) (hj.trans (Nat.le_succ j))) (hX j).large
    · intro u hu hu'
      refine ⟨(2 / u) ^ p, ?_⟩
      filter_upwards [he u hu] with j hj using ((hX j).slice hp hu hu'.le hj).1
    · intro u hu hu'
      have ht : Tendsto (fun j : ℕ => (2 / u) ^ p / ((j : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [mul_one_div, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((2 / u) ^ p)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => mirror_nonneg ..) ?_
      filter_upwards [he u hu] with j hj
      rw [le_div_iff₀ (by positivity), mul_comm]
      simpa only [Nat.cast_succ] using ((hX j).slice hp hu hu'.le hj).2
  have ho : Tendsto (fun j => prediction (X j) (n j)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (hX j).unit.symm
  exact zero_ne_one (tendsto_nhds_unique hz ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
