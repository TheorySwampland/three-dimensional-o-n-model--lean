module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Transfer

/-! A strict power gap on fixed laws gives a relative box bound at every
pair of integer radii. A finite initial segment changes only the constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log

open Critical MeasureTheory NonGaussian Orbit Filter Set

private theorem extend_bound {F : ℕ → ℝ} {L : ℝ}
    (h : ∀ᶠ n in atTop, ∀ N ≥ n, F N - F n ≤ L) :
    ∃ K : ℝ, ∀ n N : ℕ, n ≤ N → F N - F n ≤ K := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  obtain ⟨A, ha⟩ := ((Set.finite_Iic b).image fun j => |F j|).bddAbove
  have hc (j : ℕ) (hj : j ≤ b) : |F j| ≤ A := ha ⟨j, hj, rfl⟩
  have hei := abs_le.mp (hc b le_rfl)
  refine ⟨|L| + 2 * A, fun n N hn => ?_⟩
  rcases le_total b n with hl | hl
  · linarith only [hb n hl N hn, le_abs_self L, hei.1, hei.2]
  rcases le_total b N with hu | hu
  · linarith only [hb b le_rfl N hu, le_abs_self L, hei.2, (abs_le.mp (hc n hl)).1]
  · linarith only [abs_nonneg L, (abs_le.mp (hc N hu)).2, (abs_le.mp (hc n hl)).1]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r c z B : ℝ}

theorem all_radii (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) (hb : B < z)
    (hf : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), c * (3 - 2 * dimension p μ) ≤ B) :
    ∃ L : ℝ, ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      c * Real.log (boxSum ν N / boxSum ν n) - z * Real.log ((N : ℝ) / n) ≤ L := by
  obtain ⟨L, hl⟩ := box_bound hν hS hp hi hu a hb hf
  let F (n : ℕ) := c * Real.log (boxSum ν n) - z * Real.log n
  have he (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
      F N - F n = c * (Real.log (boxSum ν N) - Real.log (boxSum ν n)) -
        z * Real.log ((N : ℝ) / n) := by
    rw [Real.log_div (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn.trans hN)))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]
    unfold F
    ring
  have ht : ∀ᶠ n in atTop, ∀ N ≥ n, F N - F n ≤ L := by
    filter_upwards [hl, eventually_ge_atTop 1] with n h₁ h₂
    intro N hN
    rw [he n N h₂ hN]
    exact h₁ N hN
  obtain ⟨K, hk⟩ := extend_bound ht
  refine ⟨K, fun n N hn hN => ?_⟩
  rw [Real.log_div (Threshold.boxSum_pos hν _).ne' (Threshold.boxSum_pos hν _).ne',
    ← he n N hn hN]
  exact hk n N hN

theorem relative_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) (hb : B < z)
    (hf : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), 3 - 2 * dimension p μ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N : ℝ) / n) ^ z := by
  obtain ⟨L, hl⟩ := all_radii hν hS hp hi hu a (c := 1) hb (fun μ hμ => by simpa using hf μ hμ)
  refine ⟨Real.exp L, Real.exp_pos _, fun n N hn hN => ?_⟩
  have h₁ := div_pos (Threshold.boxSum_pos hν N) (Threshold.boxSum_pos hν n)
  have h₂ : 0 < (N : ℝ) / n := div_pos (Nat.cast_pos.mpr (hn.trans hN)) (Nat.cast_pos.mpr hn)
  apply (Real.log_le_log_iff h₁ (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow h₂]
  linarith only [hl n N hn hN]

theorem relative_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) (hb : z < B)
    (hf : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), B ≤ 3 - 2 * dimension p μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      C * ((N : ℝ) / n) ^ z ≤ boxSum ν N / boxSum ν n := by
  obtain ⟨L, hl⟩ := all_radii hν hS hp hi hu a (c := -1) (neg_lt_neg hb)
    (fun μ hμ => by simpa using neg_le_neg (hf μ hμ))
  refine ⟨Real.exp (-L), Real.exp_pos _, fun n N hn hN => ?_⟩
  have h₁ := div_pos (Threshold.boxSum_pos hν N) (Threshold.boxSum_pos hν n)
  have h₂ : 0 < (N : ℝ) / n := div_pos (Nat.cast_pos.mpr (hn.trans hN)) (Nat.cast_pos.mpr hn)
  apply (Real.log_le_log_iff (by positivity) h₁).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow h₂]
  linarith only [hl n N hn hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log
