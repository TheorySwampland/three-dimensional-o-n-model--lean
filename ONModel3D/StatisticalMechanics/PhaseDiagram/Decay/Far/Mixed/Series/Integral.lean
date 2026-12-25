module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Series

/-! The bounded tests of arrival/mixed.md (3). For each fixed lattice window all
observables are bounded. Expand the cosine in the real tensor variable and the
negative exponential in the squared modulus of the magnetic window. The bounds
uniform in the radii will be applied after integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

section Series

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

/-- Integrate a power series against a continuous signed density on a compact space. -/
theorem series_integral (hX : Continuous X) (hY : Continuous Y) (p : ℕ → ℕ) (c : ℕ → ℝ)
    (F : ℝ → ℝ) (hs : ∀ x : ℝ, HasSum (fun n => c n * x ^ p n) (F x))
    (hb : ∀ x : ℝ, 0 ≤ x → Summable (fun n => |c n| * x ^ p n)) :
    HasSum (fun n => c n * ∫ ω, Y ω * X ω ^ p n ∂μ) (∫ ω, Y ω * F (X ω) ∂μ) := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  let T (n : ℕ) (ω : Ω) := c n * (Y ω * X ω ^ p n)
  have hi (n : ℕ) : Integrable (T n) μ :=
    (continuous_const.mul (hY.mul (hX.pow _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbound (n : ℕ) : ∫ ω, ‖T n ω‖ ∂μ ≤ |B| * (|c n| * |A| ^ p n) := by
    refine (integral_mono (hi n).norm (integrable_const (|B| * (|c n| * |A| ^ p n)))
      (fun ω => ?_)).trans_eq (by simp)
    simp only [T, norm_mul, norm_pow, Real.norm_eq_abs]
    rw [mul_left_comm]
    exact mul_le_mul ((hB ω (Set.mem_univ _)).trans (le_abs_self _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        ((hA ω (Set.mem_univ _)).trans (le_abs_self _)) _) (abs_nonneg _)) (by positivity)
      (abs_nonneg _)
  have h := hasSum_integral_of_summable_integral_norm hi (Summable.of_nonneg_of_le
    (fun n => integral_nonneg fun ω => norm_nonneg _) hbound ((hb _ (abs_nonneg A)).mul_left |B|))
  have he (ω : Ω) : ∑' n, T n ω = Y ω * F (X ω) :=
    (((hs (X ω)).mul_left (Y ω)).congr_fun fun n => mul_left_comm _ _ _).tsum_eq
  simp only [he] at h
  simpa only [T, integral_const_mul] using h

end Series

/-- The coefficient of degree `2 l + 2` in the normalized cosine. -/
def coeff (t : ℝ) (l : ℕ) : ℝ := (-1) ^ l * 2 * t ^ (2 * l) / (2 * l + 2).factorial

theorem abs_coeff {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    |coeff t l| = 2 * t ^ (2 * l) / (2 * l + 2).factorial := by
  simp [coeff, abs_div, abs_mul, abs_pow, abs_of_nonneg ht]

theorem coeff_zero (t : ℝ) : coeff t 0 = 1 := by norm_num [coeff, Nat.factorial]

theorem cosine_series {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun l => coeff t l * x ^ (2 * l + 2)) (cosine t x) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos (t * x))).mul_left (-2 / t ^ 2)
  rw [sum_range_one, show (-2 / t ^ 2) *
    (Real.cos (t * x) - (-1 : ℝ) ^ 0 * (t * x) ^ (2 * 0) / ((2 * 0 : ℕ).factorial : ℝ)) = cosine t x by
      norm_num [cosine]; ring] at h
  refine h.congr_fun fun l => ?_
  rw [coeff, show 2 * (l + 1) = 2 * l + 2 by omega, pow_succ (-1 : ℝ), mul_pow,
    pow_add t]
  field_simp

theorem cosine_summable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun l => |coeff t l| * x ^ (2 * l + 2)) := by
  refine (((Real.summable_pow_div_factorial (t * x)).comp_injective
    (i := fun l : ℕ => 2 * l + 2) (fun _ _ h => by dsimp at h; omega)).mul_left (2 / t ^ 2)).congr fun l => ?_
  dsimp only [Function.comp_apply]
  rw [abs_coeff ht.le, mul_pow, pow_add t]
  field_simp

variable {U W : Window} {X : SpinConfiguration N → ℝ} {s t : ℝ}

/-- The series of the trigonometric test under the four magnetic legs. -/
theorem cosine_weigh (hX : Continuous X) (ht : 0 < t) (k : ℕ) :
    HasSum (fun l => coeff t l * weigh i j ν U W k (fun σ => X σ ^ (2 * l + 2)))
      (weigh i j ν U W k (fun σ => cosine t (X σ))) :=
  series_integral hX (continuous_field i j U W k) _ (coeff t) _ (cosine_series ht)
    (fun x _ => cosine_summable ht x)

/-- Damping the magnetic window to retain a bounded observable of the inner box. -/
def damp (i j : Fin N) (U : Window) (s : ℝ) (σ : SpinConfiguration N) : ℝ :=
  Real.exp (-s * ‖window i j U σ‖ ^ 2)

theorem continuous_damp (i j : Fin N) (U : Window) (s : ℝ) : Continuous (damp i j U s) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_window i j U).norm.pow 2))

theorem damp_weigh (hX : Continuous X) (s : ℝ) :
    HasSum (fun k => (-s) ^ k / k.factorial * weigh i j ν U W k X)
      (weigh i j ν U W 0 (fun σ => X σ * damp i j U s σ)) := by
  have h := series_integral (μ := ν.toMeasure) ((continuous_window i j U).norm.pow 2)
    ((continuous_field i j U W 0).mul hX) id (fun k => (-s) ^ k / k.factorial)
    (fun x => Real.exp (-s * x)) (fun x => by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (-s * x)).congr_fun fun n => by
        simp only [id, mul_pow]; ring)
    (fun x _ => (Real.summable_pow_div_factorial (|s| * x)).congr fun n => by
      simp only [id, abs_div, abs_pow, abs_neg, Nat.abs_cast, mul_pow]; ring)
  have he : (∫ σ, (field i j U W 0 * X) σ *
      Real.exp (-s * ((fun σ => ‖window i j U σ‖) ^ 2) σ) ∂ν.toMeasure) =
      weigh i j ν U W 0 (fun σ => X σ * damp i j U s σ) := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [damp, Pi.mul_apply, Pi.pow_apply]; ring
  rw [he] at h
  refine h.congr_fun fun k => ?_
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [field, id, Pi.mul_apply, Pi.pow_apply]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
