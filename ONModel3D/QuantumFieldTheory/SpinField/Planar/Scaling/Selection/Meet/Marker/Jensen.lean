module

public import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Weighted Jensen across a sphere, and the cost of stopping at a finite
report. The probability floor only enters the stopping cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {X Y W : Ω → ℝ} {R B κ : ℝ}

theorem square [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hX : MemLp X 2 μ) :
    ∀ᵐ x ∂μ, μ[X | m] x ^ 2 ≤ μ[X ^ 2 | m] x := by
  have hv : 0 ≤ᵐ[μ] Var[X; μ | m] := condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
  filter_upwards [hv, condVar_ae_eq_condExp_sq_sub_sq_condExp hm hX] with x hx he
  rw [he, Pi.sub_apply, Pi.pow_apply] at hx
  exact sub_nonneg.mp hx

/-- Passage to an inner sphere, with the change of unit R and all
previously retained factors W measurable on the outer side. -/
def Through (μ : Measure Ω) (W X Y : Ω → ℝ) (R : ℝ) : Prop :=
  ∃ m ≤ mΩ, AEStronglyMeasurable[m] W μ ∧ MemLp Y 2 μ ∧
    Integrable (W * Y ^ 2) μ ∧ X =ᵐ[μ] fun x => R * μ[Y | m] x

theorem Through.bound [IsFiniteMeasure μ] (h : Through μ W X Y R) (hw : 0 ≤ᵐ[μ] W) :
    (∫ x, W x * X x ^ 2 ∂μ) ≤ R ^ 2 * ∫ x, W x * Y x ^ 2 ∂μ := by
  obtain ⟨m, hm, hw', hy, hi, he⟩ := h
  have heq := condExp_mul_of_aestronglyMeasurable_left hw' hi hy.integrable_sq
  calc
    _ ≤ ∫ x, R ^ 2 * μ[W * Y ^ 2 | m] x ∂μ := by
      refine integral_mono_of_nonneg ?_ (integrable_condExp.const_mul _) ?_
      · filter_upwards [hw] with x hx using mul_nonneg hx (sq_nonneg _)
      filter_upwards [hw, he, heq, square (mΩ := mΩ) hm hy] with x hx hX hq hs
      rw [hX, hq, Pi.mul_apply, mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hx) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, integral_condExp hm]; rfl

/-- A fixed finite report has a common positive lower bound on the
probability of its non-null events. -/
def Floor (μ : Measure Ω) (m : MeasurableSpace Ω) (κ : ℝ) : Prop :=
  ∀ S, MeasurableSet[m] S → μ S ≠ 0 → κ ≤ μ.real S

theorem Floor.bound [IsFiniteMeasure μ] (h : Floor μ m κ) (hm : m ≤ mΩ)
    (hX : MemLp X 2 μ) (hb : 0 ≤ B) (hX' : (∫ x, X x ^ 2 ∂μ) < κ * B) :
    ∀ᵐ x ∂μ, μ[X ^ 2 | m] x ≤ B := by
  rw [ae_iff]
  simp only [not_le]
  let S := {x | B < μ[X ^ 2 | m] x}
  have hs : MeasurableSet[m] S :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  by_contra he
  have ha : (∫ x in S, B ∂μ) ≤ ∫ x in S, μ[X ^ 2 | m] x ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn integrable_condExp.integrableOn
      (hm _ hs) fun _ hx => le_of_lt hx
  rw [setIntegral_const, smul_eq_mul, setIntegral_condExp (f := X ^ 2) hm hX.integrable_sq hs] at ha
  exact hX'.not_ge ((mul_le_mul_of_nonneg_right (h _ hs he) hb).trans
    (ha.trans (setIntegral_le_integral hX.integrable_sq (ae_of_all _ fun _ => sq_nonneg _))))

theorem Floor.weighted [IsFiniteMeasure μ] (h : Floor μ m κ) (hm : m ≤ mΩ)
    (hX : MemLp X 2 μ) (hb : 0 ≤ B) (hX' : (∫ x, X x ^ 2 ∂μ) < κ * B)
    (hw : 0 ≤ᵐ[μ] W) (hi : Integrable W μ) :
    (∫ x, W x * μ[X ^ 2 | m] x ∂μ) ≤ B * ∫ x, W x ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · have hn : 0 ≤ᵐ[μ] μ[X ^ 2 | m] := condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    filter_upwards [hw, hn] with x hx hy using mul_nonneg hx hy
  filter_upwards [hw, Floor.bound (mΩ := mΩ) h hm hX hb hX'] with x hx hy
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
