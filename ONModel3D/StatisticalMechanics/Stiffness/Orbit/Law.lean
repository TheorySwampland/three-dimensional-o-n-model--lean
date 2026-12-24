module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Autocorrelation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! Laws of positive continuous paths that are invariant when the origin of the
path is moved with the square of the path as density, continuity/orbit-score.md,
(2). Invariance for bounded continuous functionals gives it for all nonnegative
measurable functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal


/-- Continuous real paths with locally uniform convergence. -/
abbrev Path : Type := C(ℝ, ℝ)

/-- Move the origin of a path to `s` and normalize the new value there. -/
def rebase (s : ℝ) (q : Path) : Path := ⟨fun t => q (s + t) / q s, by fun_prop⟩

/-- The maximum of the path on the unit interval. -/
def peak (q : Path) : ℝ := ‖q.restrict (Icc (0 : ℝ) 1)‖

/-- Equation (2) of the page, with the second moment of the local maximum. -/
structure IsOrbitLaw (a : ℝ) (P : Measure Path) : Prop where
  start : ∀ᵐ q ∂P, q 0 = 1
  pos : ∀ᵐ q ∂P, ∀ t, 0 < q t
  invariant : ∀ (s : ℝ) (Ψ : Path →ᵇ ℝ), ∫ q, q s ^ 2 * Ψ (rebase s q) ∂P = ∫ q, Ψ q ∂P
  mean : ∀ s, ∫ q, q s ∂P = Real.exp (-(a * s ^ 2) / 2)
  moment : ∫⁻ q, ENNReal.ofReal (peak q ^ 2) ∂P ≠ ∞

theorem continuous_peak : Continuous peak :=
  continuous_norm.comp (ContinuousMap.continuous_restrict _)

theorem le_peak (q : Path) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |q t| ≤ peak q :=
  (q.restrict (Icc (0 : ℝ) 1)).norm_coe_le_norm ⟨t, ht⟩

theorem continuous_uncurry_path : Continuous fun p : Path × ℝ => p.1 p.2 := by fun_prop

theorem measurable_path : Measurable fun p : Path × ℝ => p.1 p.2 :=
  continuous_uncurry_path.measurable

theorem measurable_rebase (s : ℝ) : Measurable (rebase s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (s + t)).div (ContinuousMap.measurable_eval s)

variable {a : ℝ} {P : Measure Path} [IsProbabilityMeasure P]

theorem IsOrbitLaw.integrable_sq (h : IsOrbitLaw a P) (s : ℝ) : Integrable (fun q : Path => q s ^ 2) P := by
  by_contra hn
  have h1 := h.invariant s 1
  simp only [FunLike.coe_one, Pi.one_apply, mul_one] at h1
  rw [integral_undef hn] at h1
  simp at h1

/-- The invariance for nonnegative measurable functionals. -/
theorem IsOrbitLaw.lintegral_rebase (h : IsOrbitLaw a P) (s : ℝ) {Ψ : Path → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ q, ENNReal.ofReal (q s ^ 2) * Ψ (rebase s q) ∂P = ∫⁻ q, Ψ q ∂P := by
  have hd : Measurable fun q : Path => ENNReal.ofReal (q s ^ 2) :=
    ((ContinuousMap.measurable_eval s).pow_const 2).ennreal_ofReal
  let ν := (P.withDensity fun q => ENNReal.ofReal (q s ^ 2)).map (rebase s)
  have hfin : IsFiniteMeasure (P.withDensity fun q => ENNReal.ofReal (q s ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal (h.integrable_sq s).2
  have hν : ν = P := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Ψ => ?_
    rw [integral_map (measurable_rebase s).aemeasurable Ψ.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← h.invariant s Ψ]
    simp [ENNReal.toReal_ofReal, sq_nonneg]
  calc _ = ∫⁻ q, Ψ q ∂ν := by
        rw [lintegral_map hΨ (measurable_rebase s)]
        exact (lintegral_withDensity_eq_lintegral_mul _ hd (hΨ.comp (measurable_rebase s))).symm
    _ = _ := by rw [hν]

omit [IsProbabilityMeasure P] in
theorem IsOrbitLaw.lintegral_eval (h : IsOrbitLaw a P) (s : ℝ) :
    ∫⁻ q, ENNReal.ofReal (q s) ∂P = ENNReal.ofReal (Real.exp (-(a * s ^ 2) / 2)) := by
  have hi : Integrable (fun q : Path => q s) P := by
    by_contra hn
    have h1 := h.mean s
    rw [integral_undef hn] at h1
    exact (Real.exp_pos _).ne h1
  rw [← h.mean s, ofReal_integral_eq_lintegral_ofReal hi (h.pos.mono fun q hq => (hq s).le)]

/-- The square integral scales with the value at the new origin. -/
theorem energy_rebase (s : ℝ) (q : Path) : energy (rebase s q) = energy q / q s ^ 2 := by
  simp only [energy, rebase, ContinuousMap.coe_mk, div_pow]
  rw [integral_div, integral_add_left_eq_self (fun t => q t ^ 2) s]

theorem measurable_energy : Measurable fun q : Path => energy q :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : Path × ℝ => p.1 p.2 ^ 2)
    (measurable_path.pow_const 2).stronglyMeasurable).measurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
