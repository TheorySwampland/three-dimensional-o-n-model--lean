module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Density
public import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complex reflection positivity on paired windows. Testing the imaginary
part on `1 + i F` identifies the two marginals, so the reflected form extends
to the full local L² space by continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate InnerProductSpace BoundedContinuousFunction

variable {I : Type*} {u v : I → SpinTest 2} {μ : FieldLaw 2}

def read (u : I → SpinTest 2) (ω : Field 2) (i : I) := ω (u i)

theorem measurable_read (u : I → SpinTest 2) : Measurable (read u) :=
  Measurable.of_eval fun i => (continuous_eval_const (u i)).measurable

def block (u : I → SpinTest 2) (s : Finset I) : C(Field 2, ↥s → ℝ) :=
  ⟨fun ω => s.restrict (read u ω), continuous_pi fun i => continuous_eval_const (u i)⟩

def form (u v : I → SpinTest 2) (s : Finset I) (F : (↥s → ℝ) →ᵇ ℂ) : Field 2 →ᵇ ℂ :=
  star (F.compContinuous (block v s)) * F.compContinuous (block u s)

theorem form_apply (s : Finset I) (F : (↥s → ℝ) →ᵇ ℂ) (ω : Field 2) :
    form u v s F ω = conj (F (block v s ω)) * F (block u s ω) := rfl

def positive : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}

theorem closed_positive : IsClosed positive :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

def FinitePositive (μ : FieldLaw 2) (u v : I → SpinTest 2) : Prop :=
  ∀ (s : Finset I) (F : (↥s → ℝ) →ᵇ ℂ), (∫ ω, form u v s F ω ∂μ.toMeasure) ∈ positive

/-- The observation index may run over all compactly supported tests in
the open positive half. The reflected tests may incorporate a conformal
factor and need not form a map on the global Schwartz space. -/
def Positive (μ : FieldLaw 2) (u v : I → SpinTest 2) : Prop :=
  ∀ F : (I → ℝ) → ℂ, MemLp F 2 (μ.toMeasure.map (read u)) →
    (∫ ω, conj (F (read v ω)) * F (read u ω) ∂μ.toMeasure) ∈ positive

private def probe {Y : Type*} [TopologicalSpace Y] (F : Y →ᵇ ℝ) : Y →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => 1 + Complex.I * F y) (by fun_prop) (1 + ‖F‖) fun y => by
      refine (norm_add_le _ _).trans ?_
      simpa using add_le_add (le_refl (1 : ℝ)) (F.norm_coe_le_norm y)

theorem FinitePositive.marginal (h : FinitePositive μ u v) :
    μ.toMeasure.map (read u) = μ.toMeasure.map (read v) := by
  let P (s : Finset I) := (μ.toMeasure.map (read v)).map s.restrict
  have hv : IsProjectiveLimit (α := fun _ : I => ℝ) (μ.toMeasure.map (read v)) P :=
    fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hv
  intro s
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  unfold P
  rw [Measure.map_map (Finset.measurable_restrict _) (measurable_read _),
    Measure.map_map (Finset.measurable_restrict _) (measurable_read _)]
  change (∫ x, F x ∂μ.toMeasure.map (block u s)) = ∫ x, F x ∂μ.toMeasure.map (block v s)
  rw [integral_map (block u s).continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (block v s).continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  have hi (w : I → SpinTest 2) : Integrable (fun ω => F (block w s ω)) μ.toMeasure :=
    (F.compContinuous (block w s)).integrable _
  rw [← sub_eq_zero, ← integral_sub (hi u) (hi v)]
  have he (ω : Field 2) : RCLike.im (form u v s (probe F) ω) =
      F (block u s ω) - F (block v s ω) := by
    change (conj (1 + Complex.I * (F (block v s ω) : ℂ)) *
      (1 + Complex.I * (F (block u s ω) : ℂ))).im = _
    simp [Complex.mul_im, sub_eq_add_neg, add_comm]
  simp_rw [← he]
  rw [integral_im ((form u v s (probe F)).integrable _)]
  exact (h s (probe F)).1

private theorem inner_read {ν : Measure (I → ℝ)}
    (hu : MeasurePreserving (read u) μ.toMeasure ν)
    (hv : MeasurePreserving (read v) μ.toMeasure ν)
    (g : Lp ℂ 2 ν) {F : (I → ℝ) → ℂ} (hg : g =ᵐ[ν] F) :
    ⟪Lp.compMeasurePreserving _ hv g, Lp.compMeasurePreserving _ hu g⟫_ℂ =
      ∫ ω, conj (F (read v ω)) * F (read u ω) ∂μ.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h₁ := (Lp.coeFn_compMeasurePreserving g hu).trans
    (hu.quasiMeasurePreserving.ae_eq_comp hg)
  have h₂ := (Lp.coeFn_compMeasurePreserving g hv).trans
    (hv.quasiMeasurePreserving.ae_eq_comp hg)
  filter_upwards [h₁, h₂] with ω hω hω'
  rw [RCLike.inner_apply, hω, hω', mul_comm]
  rfl

theorem FinitePositive.extend (h : FinitePositive μ u v) : Positive μ u v := by
  let ν := μ.toMeasure.map (read u)
  have hu : MeasurePreserving (read u) μ.toMeasure ν := ⟨measurable_read _, rfl⟩
  have hv : MeasurePreserving (read v) μ.toMeasure ν := ⟨measurable_read _, h.marginal.symm⟩
  have he (g : Lp ℂ 2 ν) :
      ⟪Lp.compMeasurePreserving _ hv g, Lp.compMeasurePreserving _ hu g⟫_ℂ ∈ positive := by
    refine (dense_cylinders ν).induction ?_ ?_ g
    · rintro y ⟨s, F, hy⟩
      rw [inner_read hu hv y hy]
      exact h s F
    · exact closed_positive.preimage ((Lp.isometry_compMeasurePreserving hv).continuous.inner
        (Lp.isometry_compMeasurePreserving hu).continuous)
  intro F hf
  rw [← inner_read hu hv _ hf.coeFn_toLp]
  exact he _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
