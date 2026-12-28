module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Basic

/-!
# Passing a reflected quadratic form to a weak limit

Only bounded continuous functions are passed to the weak limit. The
truncation is removed under the limiting law, where all polynomial
moments exist.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

def trim (n : ℕ) (x : ℝ) : ℝ := min (max (-(n : ℝ)) x) n

theorem continuous_trim (n : ℕ) : Continuous (trim n) :=
  (continuous_const.max continuous_id).min continuous_const

theorem trim_le (n : ℕ) (x : ℝ) : |trim n x| ≤ n := by
  rw [trim, abs_le]
  exact ⟨le_min (le_max_left _ _) (neg_le_self (Nat.cast_nonneg _)), min_le_right _ _⟩

theorem trim_le_abs (n : ℕ) (x : ℝ) : |trim n x| ≤ |x| := by
  rw [trim, abs_le]
  exact ⟨le_min ((neg_abs_le x).trans (le_max_right _ _))
    ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg _)),
    min_le_of_left_le (max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _))
      (le_abs_self _))⟩

theorem trim_eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, trim n x = x := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop |x|)] with n hn
  rw [trim, max_eq_right (abs_le.mp hn).1, min_eq_left (abs_le.mp hn).2]

variable {F G : SpinField.Field 1 → ℝ}

theorem trim_tendsto (hF : Continuous F) (hG : Continuous G)
    (hi : Integrable (fun ω => F ω * G ω) μ.toMeasure) :
    Tendsto (fun n => ∫ ω, trim n (F ω) * trim n (G ω) ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, F ω * G ω ∂μ.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => |F ω * G ω|)
    (fun n => (((continuous_trim n).comp hF).mul
      ((continuous_trim n).comp hG)).aestronglyMeasurable) hi.abs ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (trim_le_abs _ _) (trim_le_abs _ _) (abs_nonneg _) (abs_nonneg _)
  filter_upwards with ω
  apply tendsto_const_nhds.congr'
  filter_upwards [trim_eventually (F ω), trim_eventually (G ω)] with n hu hv
  rw [hu, hv]

theorem continuous_grid (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) :
    Continuous (grid ν s q) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul ((continuous_pin _ _ _ _ _).sub continuous_const)).smul continuous_const

theorem Row.trim_weak (r : Row ν s q μ C) (hF : Continuous F) (hG : Continuous G) (n : ℕ) :
    Tendsto (fun j => ∫ σ, trim n (F (grid ν (s j) (q j) σ)) *
          trim n (G (grid ν (s j) (q j) σ)) ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, trim n (F ω) * trim n (G ω) ∂μ.toMeasure)) := by
  let P : SpinField.Field 1 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => trim n (F ω) * trim n (G ω))
    (((continuous_trim n).comp hF).mul ((continuous_trim n).comp hG))
    (n * (n : ℝ)) fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (trim_le _ _) (trim_le _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp r.converges P).congr
  intro j
  rw [laws, law, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_grid _ _ _).measurable.aemeasurable P.continuous.aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
