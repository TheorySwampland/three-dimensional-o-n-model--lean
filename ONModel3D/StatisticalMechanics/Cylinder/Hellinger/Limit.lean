module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Replacement
public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Clip
import Mathlib.Tactic

/-! A finite ratio test has a computable quadratic error. The missing
mass in the mixed law costs at most twice the deficit of its factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

def discrepancy (ν : Measure Y) (a b : Y → ℝ) (q : ℝ) (f : Y →ᵇ ℝ) :=
  1 - 2 * (q * ∫ y, f y * (a y * b y) ∂ν) + ∫ y, (f y * b y)^2 ∂ν

omit [OpensMeasurableSpace Y] in
theorem Read.test_square (r : Read μ X u v ν a b q) (f : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, (f (X n x) * v n x)^2 ∂μ n)
      atTop (𝓝 (∫ y, (f y * b y)^2 ∂ν)) := by
  simp only [mul_pow]
  simpa only [mul_apply, sq] using r.square (f * f)

theorem Read.limit (r : Read μ X u v ν a b q) (hX : ∀ᶠ n in atTop, Measurable (X n))
    (f : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, (u n x - f (X n x) * v n x)^2 ∂μ n)
      atTop (𝓝 (discrepancy ν a b q f)) := by
  have ht := (tendsto_const_nhds (x := 1) |>.sub ((r.mixed f).const_mul 2)).add (r.test_square f)
  refine ht.congr' ?_
  filter_upwards [r.eventually, hX] with n h hn
  rw [square_sub h.1 (test_mem f hn h.2.1), h.2.2]
  simp only [mul_left_comm (u n _) (f _)]

theorem Density.discrepancy_le (h : Density ν a b K) (hM : 1 ≤ M) (hq : q ≤ 1) :
    discrepancy ν a b q (h.cut hM) ≤ K / M^2 + 2 * (1-q) := by
  calc
    _ = (∫ y, (a y - h.cut hM y * b y)^2 ∂ν) +
        2 * (1-q) * (∫ y, h.cut hM y * (a y * b y) ∂ν) := by
      rw [discrepancy, square_sub h.mem_a (h.cut_mem hM), h.na]
      simp only [mul_left_comm (a _) (h.cut hM _)]
      ring
    _ ≤ _ := add_le_add (h.cut_error hM)
      (mul_le_of_le_one_right (mul_nonneg zero_le_two (sub_nonneg.mpr hq)) (h.cut_mixed hM))

theorem allowance {K M q : ℝ} (hk : 0 ≤ K) (hM : 1 ≤ M) (hq : q ≤ 1) :
    √(K / M^2 + 2 * (1-q)) ≤ √K / M + 2 * √(1-q) := by
  have hm : 0 < M := one_pos.trans_le hM
  have hq' := sub_nonneg.mpr hq
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hs : (√K / M)^2 = K / M^2 := by rw [div_pow, sq_sqrt hk]
  nlinarith only [hs, sq_sqrt hq', hq', show 0 ≤ √K / M * √(1-q) by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
