module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Mixed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-! The conditional mean and its second-moment fluctuation under the actual Gibbs measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open MeasureTheory
open FixedCenter.Large.Sign (Blind)

theorem continuous_F (N : ℕ+) (β : ℝ) (p : Site →+ T) (h : ℝ) : Continuous (F (N := N) β p h) :=
  Sign.continuous_expectation Sign.continuous_action (Radial.continuous_extensive N T)

theorem blind_F (N : ℕ+) (β : ℝ) (p : Site →+ T) (h : ℝ) : Blind 0 (F (N := N) β p h) :=
  Sign.blind_expectation _ _

theorem F_mean (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :
    F β p h σ = mean (action β p h) σ (sample σ) := expectation_eq _ _ _

theorem residual_flip (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (ε : T → ℤˣ) :
    Blocks.residual β p h (flip 0 ε σ) = sample σ ε - F β p h σ := by
  change sample σ ε - F β p h (flip 0 ε σ) = _
  rw [blind_F N β p h ε σ]

theorem C_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :
    C β p h σ i = cov (action β p h) σ (sample σ) (bit i) := by
  simp only [C, F_mean, sub_mul, mean_sub, mean_mul, cov, sample]

theorem cov_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :
    Blocks.cov β p h σ i = axis σ i * C β p h σ i := by
  rw [Blocks.cov, expectation_eq, C, ← mean_mul]
  refine congrArg _ (funext fun ε => ?_)
  rw [residual_flip, Sign.axis_flip]
  change (sample σ ε - F β p h σ) * (bit i ε * axis σ i) =
    axis σ i * ((sample σ ε - F β p h σ) * bit i ε)
  ring

theorem second_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :
    Sign.expectation (action β p h) (fun s => (Radial.extensive s - F β p h s)^2) σ =
      cov (action β p h) σ (sample σ) (sample σ) := by
  rw [expectation_eq]
  simp_rw [blind_F N β p h _ σ]
  let H := action (N := N) β p h
  change mean H σ (fun ε => (sample σ ε - F β p h σ)^2) = _
  simp only [sq, sub_mul, mul_sub, mean_sub, mean_mul, mean_right, mean_const, F_mean, cov, H]
  ring

omit [AddCommGroup T] [DecidableEq T] in
theorem integral_le_of_bound {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]
    {Y : (T → Spin N) → ℝ} {B : ℝ} (hy : Bound μ Y B) : (∫ σ, Y σ ∂μ) ≤ B := by
  have hj := ((by decide : Even 4).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow _).continuousOn isClosed_univ (f := Y) (μ := μ)
    (ae_of_all _ fun _ => Set.mem_univ _)
    (hy.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hy.continuous.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _))
  have he : |∫ σ, Y σ ∂μ| ^ 4 ≤ B ^ 4 := by
    rw [Even.pow_abs (by decide : Even 4)]
    exact hj.trans hy.integral
  exact (le_abs_self _).trans ((pow_le_pow_iff_left₀ (abs_nonneg _) hy.nonneg
    (by decide : (4:ℕ) ≠ 0)).mp he)

theorem variance_est {K : ℝ} (hβ : 0 ≤ β)
    (ht : Tail (Ghost.law N β p h) (action β p h) K) :
    (∫ σ, (Radial.extensive σ - F β p h σ)^2 ∂Ghost.law N β p h) ≤
      8 * (49 * K) * Fintype.card T := by
  obtain ⟨a,ha⟩ := ht.budget
  have hf : Continuous fun σ => (Radial.extensive σ - F (N := N) β p h σ) ^ 2 := ((Radial.continuous_extensive N T).sub (continuous_F N β p h)).pow 2
  have he := Sign.integral_expectation β p h hf (G := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one, second_eq] at he
  exact he.trans_le (integral_le_of_bound (ha.bound_variance hβ))

omit [Fintype T] in
theorem bit_reading (N : ℕ+) (p : Site →+ T) (i : T) :
    Reading (N := N) (fun _ => bit i) (near p i) 1 :=
  ⟨fun _ => continuous_const, fun _ =>
    (local_bit i).mono (singleton_subset_iff.mpr (near_self p i)) le_rfl⟩

variable {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ] {K : ℝ} {a : T → T → ℝ}

theorem Budget.bound_C (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β) (i : T) :
    Bound μ (fun σ => C β p h σ i) (4 * (49 * K)) := by
  simp_rw [C_eq]
  simpa only [mul_one] using ha.sample_near hβ (bit_reading N p i) zero_le_one

theorem Budget.bound_A (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β) (i : T) :
    Bound μ (fun σ => Blocks.cov β p h σ i) (4 * (49 * K)) := by
  simp_rw [cov_eq]
  simpa only [one_mul, Function.comp_apply] using (ha.bound_C hβ i).mul
    ((continuous_apply i).comp Sign.continuous_axis) zero_le_one (fun σ => spin_le (σ i) 0)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
