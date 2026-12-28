module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

/-! A positive dilation acts on the entire vector field. Its normalization
is determined by the first component of the same real probe at every scale.
The ratio of raw lattice units includes a further factor of cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

/-- Standard deviation in a centered law, measured with the reference probe. -/
def deviation (p : RealTest) (μ : FieldLaw 2) : ℝ :=
  Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure)

/-- Pull back the arguments of both spin components. -/
def pullLaw (r : Spacing) (μ : FieldLaw 2) : FieldLaw 2 :=
  μ.map (fun ω => ω.comp (Dilation.pull r))

/-- Put the first probe variance back in unit normalization. -/
def normalize (p : RealTest) (μ : FieldLaw 2) : FieldLaw 2 :=
  μ.map (fun ω => (deviation p μ)⁻¹ • ω)

/-- Normalized field at relative spacing r. -/
def act (p : RealTest) (r : Spacing) (μ : FieldLaw 2) : FieldLaw 2 :=
  normalize p (pullLaw r μ)

/-- Relative size of the raw probe, before dividing by its standard deviation. -/
def gain (p : RealTest) (r : Spacing) (μ : FieldLaw 2) : ℝ :=
  r.val ^ 3 * deviation p (pullLaw r μ)

/-- Logarithmic time increases as the lattice spacing decreases. -/
def timeAct (p : RealTest) (t : ℝ) : FieldLaw 2 → FieldLaw 2 :=
  act p (Selection.Speed.spacing t)

theorem deviation_pull (p : RealTest) (r : Spacing) (μ : FieldLaw 2) :
    deviation p (pullLaw r μ) = deviation (Dilation.probe r p) μ := by
  have hc : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  have he : Continuous (fun ω : Field 2 => (ω (componentTest 0 p)) ^ 2) :=
    (continuous_eval_const _).pow 2
  rw [deviation, pullLaw, ProbabilityMeasure.toMeasure_map, integral_map
    hc.measurable.aemeasurable he.aestronglyMeasurable]
  rfl

theorem deviation_pull_pos (hp : p ≠ 0) (hn : IsNondegenerate μ) (r : Spacing) :
    0 < deviation p (pullLaw r μ) := by
  rw [deviation_pull]
  exact Real.sqrt_pos.mpr (hn.2 0 _ (Dilation.probe_ne_zero r hp))

theorem gain_pos (hp : p ≠ 0) (hn : IsNondegenerate μ) (r : Spacing) :
    0 < gain p r μ :=
  mul_pos (pow_pos r.property 3) (deviation_pull_pos hp hn r)

theorem deviation_map_smul (p : RealTest) (μ : FieldLaw 2) {c : ℝ} (hc : 0 ≤ c) :
    deviation p (μ.map (fun ω => c • ω)) = c * deviation p μ := by
  rw [deviation, second_map_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  rfl

theorem deviation_eq_one (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) : deviation p μ = 1 := by
  rw [deviation, (cluster_unit hν hS hp hμ).2, Real.sqrt_one]

theorem normalize_map_smul (hv : deviation p μ = 1) {c : ℝ} (hc : 0 < c) :
    normalize p (μ.map (fun ω => c • ω)) = μ := by
  rw [normalize, deviation_map_smul p μ hc.le, hv, mul_one, map_smul_map_smul,
    inv_mul_cancel₀ hc.ne']
  simp only [one_smul]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

theorem map_normalize (h : 0 < deviation p μ) :
    (normalize p μ).map (fun ω => deviation p μ • ω) = μ := by
  rw [normalize, map_smul_map_smul, mul_inv_cancel₀ h.ne']
  simp only [one_smul]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

theorem normalize_eq (h : deviation p μ = 1) : normalize p μ = μ := by
  rw [normalize, h, inv_one]
  simp only [one_smul]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
