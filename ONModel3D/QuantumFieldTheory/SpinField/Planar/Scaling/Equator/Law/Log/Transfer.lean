module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Slope

/-! The reciprocal-mesh variance comparison costs a bounded logarithmic
error at each endpoint. All interval lengths and starting radii are
allowed once the inner radius is sufficiently large. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r c z B d : ℝ}

private theorem compare_logs {L U X b n : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hx : 0 < X) (hb : 0 < b) (hn : 0 < n)
    (hl : L * X ≤ b ^ 2 * n ^ 3) (hu : b ^ 2 * n ^ 3 ≤ U * X) :
    |3 * Real.log n + 2 * Real.log b - Real.log X| ≤ |Real.log L| + |Real.log U| := by
  have h₁ := Real.log_le_log (mul_pos hL hx) hl
  have h₂ := Real.log_le_log (by positivity) hu
  rw [Real.log_mul hL.ne' hx.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h₁
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hU.ne' hx.ne',
    Real.log_pow, Real.log_pow] at h₂
  norm_num at h₁ h₂
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log L), abs_nonneg (Real.log U)],
    by linarith [le_abs_self (Real.log U), abs_nonneg (Real.log L)]⟩

theorem value_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (c z : ℝ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      |value ν S p c z (Real.log n) - (c * Real.log (boxSum ν n) - z * Real.log n)| ≤ K := by
  obtain ⟨L, U, hL, hU, hc⟩ := reciprocal_comparison hν hS hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc _ Nat.succ_pos (tendsto_add_atTop_nat 1))
  refine ⟨|c| * (|Real.log L| + |Real.log U|), eventually_atTop.mpr ⟨N + 1, ?_⟩⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨hb, hl, hu⟩ := hN k (by omega)
  have hk : 0 < (↑(k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have he : spacing (Real.log (k + 1 : ℕ)) = reciprocal (k + 1) (Nat.succ_pos k) := by
    apply Subtype.ext
    exact (Real.exp_neg _).trans (congrArg Inv.inv (Real.exp_log hk))
  unfold value
  rw [he, sub_sub_sub_cancel_right, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (compare_logs hL hU (Threshold.boxSum_pos hν _) hb hk hl hu) (abs_nonneg _)

theorem box_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) (hb : B < z)
    (hf : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), c * (3 - 2 * dimension p μ) ≤ B) :
    ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ N ≥ n,
      c * (Real.log (boxSum ν N) - Real.log (boxSum ν n)) - z * Real.log ((N : ℝ) / n) ≤ L := by
  obtain ⟨L, hL⟩ := value_bound hν hS hp hi hu a hb hf
  obtain ⟨K, hK⟩ := value_error hν hS hp c z
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hK
  refine ⟨L + 2 * K, ?_⟩
  filter_upwards [ht.eventually hL, eventually_ge_atTop n₀, eventually_gt_atTop 0]
    with n hn hn' hp'
  intro N hN
  have h₁ : 0 < (n : ℝ) := Nat.cast_pos.mpr hp'
  have h₂ : (n : ℝ) ≤ N := Nat.cast_le.mpr hN
  have h₃ := hn (Real.log N) (Real.log_le_log h₁ h₂)
  rw [Real.log_div (h₁.trans_le h₂).ne' h₁.ne']
  dsimp only [Function.comp_apply] at h₃
  linarith only [h₃, (abs_le.mp (hn₀ n hn')).2, (abs_le.mp (hn₀ N (hn'.trans hN))).1]

theorem slope_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hf : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), c * (3 - 2 * dimension p μ) ≤ B)
    (hd : d ∈ longPowers ν) : c * d ≤ B := by
  obtain ⟨n, N, hn, ht, hl⟩ := hd
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := exists_between h
  obtain ⟨L, hL⟩ := box_bound hν hS hp hi hu a hz hf
  have hsmall := (Real.tendsto_log_atTop.comp ht).const_div_atTop L
  have hle : c * d - z ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((hl.const_mul c).sub_const z) hsmall ?_
    filter_upwards [hn.eventually hL, hn.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop 1)] with j hj hp' hr
    have hn' : 0 < (n j : ℝ) := Nat.cast_pos.mpr hp'
    have hj' : n j ≤ N j := Nat.cast_le (α := ℝ) |>.mp
      (by simpa using ((lt_div_iff₀ hn').mp hr).le)
    dsimp only [Function.comp_apply]
    rw [← mul_div_assoc, div_sub' (Real.log_pos hr).ne', div_le_div_iff_of_pos_right
      (Real.log_pos hr), mul_comm (Real.log _)]
    exact hj _ hj'
  exact hz'.not_ge (sub_nonpos.mp hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log
