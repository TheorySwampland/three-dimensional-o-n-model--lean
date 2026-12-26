module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockLimit
import Mathlib.Tactic

/-! A quadratic tilt of the zero-field torus. Its entropy controls tests of all spatial translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram
open PhaseDiagram.Periodic (blockMean)
open PhaseDiagram.Length (logTilt)

variable {N : ℕ+} {T : Type}

theorem block_bound (B : Finset T) (σ : PeriodicConfig N T) : ‖blockMean B σ‖ ≤ 1 := by
  by_cases he : B = ∅
  · simp [blockMean, he]
  have hn : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr (ne_empty_iff_nonempty.mp he)
  rw [blockMean, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn]
  exact (norm_sum_le _ _).trans_eq (by simp)

variable [Fintype T]

theorem mean_bound (σ : PeriodicConfig N T) : ‖torusMean σ‖ ≤ 1 := by
  simpa only [blockMean, card_univ, torusMean] using block_bound univ σ

def source (s : ℝ) (σ : PeriodicConfig N T) := s * ‖torusMean σ‖^2

theorem source_bound (s : ℝ) (σ : PeriodicConfig N T) : |source s σ| ≤ |s| := by
  rw [source, abs_mul, abs_of_nonneg (sq_nonneg ‖torusMean σ‖)]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  simpa using pow_le_pow_left₀ (norm_nonneg _) (mean_bound σ) 2

theorem continuous_source (s : ℝ) : Continuous (source (N := N) (T := T) s) :=
  ((continuous_torusMean N T).norm.pow 2).const_mul s

variable [AddCommGroup T]

theorem source_shift (s : ℝ) (a : T) (σ : PeriodicConfig N T) :
    source s (torusShift a σ) = source s σ := by
  have he : torusMean (torusShift a σ) = torusMean σ :=
    congrArg ((Fintype.card T : ℝ)⁻¹ • ·) (Equiv.sum_comp (Equiv.addLeft a) (fun x => (σ x).val))
  rw [source, source, he]

variable (N : ℕ+) (β : ℝ) (p : Site →+ T) (s : ℝ)

def law (N : ℕ+) (β : ℝ) (p : Site →+ T) (s : ℝ) : ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β p).toMeasure.tilted (source s), isProbabilityMeasure_tilted
    ((continuous_source s).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

theorem integral_law (f : PeriodicConfig N T → ℝ) :
    (∫ σ, f σ ∂(law N β p s).toMeasure) =
      (∫ σ, f σ * Real.exp (source s σ) ∂(torusLaw N β p).toMeasure) /
        ∫ σ, Real.exp (source s σ) ∂(torusLaw N β p).toMeasure := by
  rw [law, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  apply integral_congr_ae
  filter_upwards with σ
  rw [smul_eq_mul, mul_comm, mul_div_assoc]

theorem stationary : StationaryPeriod (law N β p s) := by
  intro a
  refine ⟨(continuous_torusShift N a).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_torusShift N a).measurable.aemeasurable
    F.continuous.aestronglyMeasurable, integral_law, integral_law]
  have he := (stationary_torusLaw N β p).integral_shift a
    (F.continuous.mul (continuous_source s).rexp)
  simp only [source_shift, Pi.mul_apply] at he
  rw [he]

def state := periodLaw p (law N β p s)

theorem invariant : IsTranslationInvariant (state N β p s) :=
  stationary_periodLaw p (stationary N β p s)

def moment := ∫ σ, ‖torusMean σ‖^2 ∂(law N β p s).toMeasure

theorem variational :
    logTilt (torusLaw N β p).toMeasure (source s) ≤ s * moment N β p s := by
  have h := Quenched.logTilt_sub_le_integral_sub (torusLaw N β p).toMeasure (continuous_source s)
    (continuous_const (y := (0 : ℝ)))
  simpa only [logTilt, Real.exp_zero, integral_const, probReal_univ, one_smul, Real.log_one,
    sub_zero, source, integral_const_mul, law, ProbabilityMeasure.coe_mk, moment] using h


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
