module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Integral

/-! The law of a finite quotient with an additional continuous energy. The
logarithm of its normalization is at most the mean of the added energy, and a
translation of the test can be moved to the added energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

omit [AddCommGroup T] in
theorem integrable_torus (ρ : ProbabilityMeasure (PeriodicConfig N T))
    {F : PeriodicConfig N T → ℝ} (hF : Continuous F) : Integrable F ρ.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The law of the quotient with the additional energy `H`. -/
def loadLaw (β : ℝ) (p : Site →+ T) (H : C(PeriodicConfig N T, ℝ)) :
    ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β p).toMeasure.tilted H,
    isProbabilityMeasure_tilted (integrable_torus _ H.continuous.rexp)⟩

theorem load_pos (β : ℝ) (p : Site →+ T) (H : C(PeriodicConfig N T, ℝ)) :
    0 < ∫ η, Real.exp (H η) ∂(torusLaw N β p).toMeasure :=
  integral_exp_pos (integrable_torus _ H.continuous.rexp)

theorem integral_loadLaw (β : ℝ) (p : Site →+ T) (H : C(PeriodicConfig N T, ℝ))
    (F : PeriodicConfig N T → ℝ) :
    (∫ η, F η ∂(loadLaw β p H).toMeasure) =
      (∫ η, F η * Real.exp (H η) ∂(torusLaw N β p).toMeasure) /
        ∫ η, Real.exp (H η) ∂(torusLaw N β p).toMeasure := by
  rw [loadLaw, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, mul_div_assoc]

/-- The logarithm of an exponential moment is at most the mean under the tilted law. -/
theorem log_load_le (β : ℝ) (p : Site →+ T) (H : C(PeriodicConfig N T, ℝ)) :
    Real.log (∫ η, Real.exp (H η) ∂(torusLaw N β p).toMeasure) ≤
      ∫ η, H η ∂(loadLaw β p H).toMeasure := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := (loadLaw β p H).toMeasure) (f := fun η => -H η)
    (Eventually.of_forall fun _ => Set.mem_univ _)
    (integrable_torus _ H.continuous.neg) (integrable_torus _ H.continuous.neg.rexp)
  have he : (∫ η, Real.exp (-H η) ∂(loadLaw β p H).toMeasure) =
      (∫ η, Real.exp (H η) ∂(torusLaw N β p).toMeasure)⁻¹ := by
    rw [integral_loadLaw]
    simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero, integral_const, probReal_univ,
      one_smul, one_div]
  rw [he, integral_neg, Real.exp_neg] at hj
  exact (Real.log_le_iff_le_exp (load_pos β p H)).mpr
    ((inv_le_inv₀ (Real.exp_pos _) (load_pos β p H)).mp hj)

/-- Move a translation from the test to the added energy. -/
def shiftLoad (x : T) (H : C(PeriodicConfig N T, ℝ)) : C(PeriodicConfig N T, ℝ) :=
  H.comp ⟨torusShift x, continuous_torusShift N x⟩

omit [Fintype T] in
theorem torusShift_neg (x : T) (η : PeriodicConfig N T) :
    torusShift x (torusShift (-x) η) = η := by
  funext y
  simp [torusShift]

theorem integral_loadLaw_shift (β : ℝ) (p : Site →+ T) (H : C(PeriodicConfig N T, ℝ)) (x : T)
    {F : PeriodicConfig N T → ℝ} (hF : Continuous F) :
    (∫ η, F (torusShift x η) ∂(loadLaw β p H).toMeasure) =
      ∫ η, F η ∂(loadLaw β p (shiftLoad (-x) H)).toMeasure := by
  have hs := (stationary_torusLaw N β p).integral_shift (-x)
    (F := fun η => F (torusShift x η) * Real.exp (H η))
    ((hF.comp (continuous_torusShift N x)).mul H.continuous.rexp)
  have h1 := (stationary_torusLaw N β p).integral_shift (-x) (F := fun η => Real.exp (H η))
    H.continuous.rexp
  simp only [torusShift_neg] at hs
  rw [integral_loadLaw, integral_loadLaw, ← hs, ← h1]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
