module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Half
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole

/-! Extend one real magnetic component to bounded densities on the
three-sphere by the same physical two-point form. The estimates only
concern the stereographic source and its subwindows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

theorem valued_mem (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    MemLp (fun ω : Field 2 => (c • ω) (componentTest 0 f)) 2 μ.toMeasure :=
  Sphere.reading_mem hu f

def valued (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    Lp ℝ 2 μ.toMeasure :=
  (valued_mem hu f).toLp _

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)

theorem valued_ae (f : RealTest) :
    ⇑(valued hu f) =ᵐ[μ.toMeasure] fun ω => (c • ω) (componentTest 0 f) :=
  Sphere.evaluation_ae hu f

def product (Δ : ℝ) (p q : Point 2 → ℝ) (x : Point 2 × Point 2) : ℝ :=
  Collision.powerKernel Δ x.1 x.2 * p x.1 * q x.2

theorem valued_inner (f g : RealTest) :
    ⟪valued hu f,valued hu g⟫_ℝ = ∫ x, product Δ f g x := by
  rw [L2.inner_def]
  have hi := hu 0 0 f g
  simp only [ite_true] at hi
  refine Eq.trans ?_ hi.2.2
  have h := hi.2.1.aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map] at h ⊢
  erw [integral_map (scale_law μ c).measurable.aemeasurable h]
  refine integral_congr_ae ?_
  filter_upwards [valued_ae hu f,valued_ae hu g] with ω ha hb
  rw [Real.inner_apply,ha,hb]
  rfl

/-- A positive observation is measured below the full source density. -/
structure Below (Δ : ℝ) (p : Point 2 → ℝ) : Prop where
  measurable : Measurable p
  range : ∀ x, p x ∈ Icc 0 (weight (3-Δ) x)

variable {p q : Point 2 → ℝ}

theorem Below.bound (hp : Below Δ p) (hq : Below Δ q) (hΔ : 0 < Δ)
    (x : Point 2 × Point 2) : ‖product Δ p q x‖ ≤ envelope Δ x := by
  have hk : 0 ≤ Collision.powerKernel Δ x.1 x.2 :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  obtain ⟨hf,hf'⟩ := hp.range x.1
  obtain ⟨hg,hg'⟩ := hq.range x.2
  rw [product,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hk hf) hg)]
  exact mul_le_mul (mul_le_mul (kernel_le hΔ _ _) hf' hf (by positivity))
    hg' hg (mul_nonneg (by positivity) (weight_pos _ _).le)

theorem Below.integrable (hp : Below Δ p) (hq : Below Δ q) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Integrable (product Δ p q) := by
  refine (envelope_integrable hΔ).mono' (Measurable.aestronglyMeasurable ?_)
    (.of_forall (hp.bound hq hΔ.1))
  unfold product Collision.powerKernel Critical.Interaction.radius
  exact ((Measurable.pow_const (by fun_prop) _).mul (hp.measurable.comp measurable_fst)).mul
    (hq.measurable.comp measurable_snd)

theorem product_limit (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f g : ι → Point 2 → ℝ}
    (hf : ∀ i, Below Δ (f i)) (hg : ∀ i, Below Δ (g i))
    (hm : ∀ᵐ x, Tendsto (fun i => f i x) l (𝓝 (p x)))
    (hn : ∀ᵐ x, Tendsto (fun i => g i x) l (𝓝 (q x))) :
    Tendsto (fun i => ∫ x, product Δ (f i) (g i) x) l (𝓝 (∫ x, product Δ p q x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (envelope Δ)
    (.of_forall fun i => ((hf i).integrable (hg i) hΔ).aestronglyMeasurable)
    (.of_forall fun i => .of_forall ((hf i).bound (hg i) hΔ.1)) (envelope_integrable hΔ) ?_
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm, Measure.quasiMeasurePreserving_snd.ae hn]
    with x hx hy
  exact (hx.const_mul _).mul hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
