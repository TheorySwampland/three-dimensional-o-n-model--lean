module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.StatisticalMechanics.Cylinder

/-! Plane reflection positivity for one bounded continuous readout of
finitely many real windows. Each window is supported at strictly
positive first coordinate. On a mesh the readout depends on finitely
many spins beyond the mirror, and weak convergence passes the
inequality to every cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Reflection

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation Scaling
open Scaling.Collision.Mirror (point point_apply reflect reflect_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint latticeTimeReflection)
open scoped Topology InnerProductSpace BoundedContinuousFunction

/-- A compact window which vanishes outside the open positive half-space. -/
def Ahead (f : RealTest) : Prop :=
  HasCompactSupport ⇑f ∧ ∀ x, f x ≠ 0 → 0 < x 0

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {z : Spacing → Spacing}

theorem continuous_observe {I : Type} (j : I → Fin 2) (f : I → RealTest)
    {F : (I → ℝ) → ℝ} (hF : Continuous F) : Continuous (observe j f F) :=
  hF.comp (continuous_pi fun _ => continuous_eval_const _)

private theorem point_reflect (a : ℝ) (x : Site) :
    point 0 (latticePoint a (latticeTimeReflection x)) = latticePoint a x := by
  funext i
  rw [point_apply]
  by_cases hi : i = 0 <;> simp [latticePoint, latticeTimeReflection, hi]

theorem sample_reflect (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (σ : SpinConfiguration 2) (i : Fin 2) (f : RealTest) :
    ((z a).val • S a σ) (componentTest i (reflect 0 f)) =
      ((z a).val • S a (σ ∘ latticeTimeReflection)) (componentTest i f) := by
  have h := latticeTimeReflection.hasSum_iff.mpr
    ((lattice_scaled hS z a).2 σ (componentTest i (reflect 0 f)))
  apply h.unique
  apply ((lattice_scaled hS z a).2 (σ ∘ latticeTimeReflection) (componentTest i f)).congr_fun
  intro x
  have he : reflect 0 f (latticePoint a.val (latticeTimeReflection x)) =
      f (latticePoint a.val x) := by
    rw [reflect_apply, point_reflect]
  exact congrArg (fun t : ℝ => (a.val ^ 3 * (z a).val) *
    ⟪t • EuclideanSpace.single i (1 : ℝ), (σ (latticeTimeReflection x)).val⟫_ℝ) he

private theorem reads_sample (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (i : Fin 2) {f : RealTest} (hf : Ahead f) :
    ∀ᶠ r in atTop, ReadsPositiveTime r
      (fun σ => ((z a).val • S a σ) (componentTest i f)) := by
  let R : OrderedPhase.Scale := ⟨a.val⁻¹, inv_pos.mpr a.property⟩
  obtain ⟨m, hm⟩ := OrderedPhase.exists_sample_box R f hf.1
  filter_upwards [StatisticalMechanics.eventually_subset_box (box m)] with r hr σ τ he
  apply ((lattice_scaled hS z a).2 σ (componentTest i f)).unique
  apply ((lattice_scaled hS z a).2 τ (componentTest i f)).congr_fun
  intro x
  change (a.val ^ 3 * (z a).val) *
      ⟪f (latticePoint a.val x) • EuclideanSpace.single i (1 : ℝ), (σ x).val⟫_ℝ =
    (a.val ^ 3 * (z a).val) *
      ⟪f (latticePoint a.val x) • EuclideanSpace.single i (1 : ℝ), (τ x).val⟫_ℝ
  by_cases hx : f (latticePoint a.val x) = 0
  · rw [hx, zero_smul]
    exact congrArg (_ * ·) ((inner_zero_left _).trans (inner_zero_left _).symm)
  have hb : x ∈ box m := by
    by_contra hh
    have h := hm x hh
    rw [OrderedPhase.samplePoint_eq_latticePoint, show R.val⁻¹ = a.val from inv_inv _] at h
    exact hx h
  have ht : 0 < a.val * (x 0 : ℝ) := hf.2 _ hx
  have hp : 0 < x 0 := by exact_mod_cast pos_of_mul_pos_right ht a.property.le
  rw [he x (hr hb) hp]

variable {I : Type} [Fintype I] {g : I → RealTest} {F : (I → ℝ) → ℝ}

theorem lattice_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (j : I → Fin 2)
    (hg : ∀ i, Ahead (g i)) (hF : Continuous F) :
    0 ≤ ∫ ω, observe j g F ω * observe j (reflect 0 ∘ g) F ω ∂(law ν S z a).toMeasure := by
  let G := fun σ => observe j g F ((z a).val • S a σ)
  have hG : Continuous G :=
    (continuous_observe j g hF).comp ((lattice_scaled hS z).continuous a)
  obtain ⟨r, hr⟩ := (eventually_all.mpr fun i => reads_sample hS z a (j i) (hg i)).exists
  have h := timeReflection_of_axis ((Threshold.reflected hν).1.axis 0 0) r G hG
    (fun σ τ he => congrArg F (funext fun i => hr i σ τ he))
  have hi := integral_map (μ := ν.toMeasure) (lattice_scaled hS z a).1.aemeasurable
    (f := fun ω => observe j g F ω * observe j (reflect 0 ∘ g) F ω)
    ((continuous_observe j g hF).mul (continuous_observe j _ hF)).aestronglyMeasurable
  rw [law, ProbabilityMeasure.toMeasure_map]
  refine (h.trans_eq (integral_congr_ae (Eventually.of_forall fun σ => ?_))).trans_eq hi.symm
  refine (mul_comm _ _).trans (congrArg (G σ * ·) (congrArg F (funext fun i => ?_)))
  exact (sample_reflect hS z a σ (j i) (g i)).symm

/-- The two mirror halves of a bounded continuous readout have a
nonnegative pairing in every subsequential scaling limit. -/
theorem limit_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {a : ℕ → Spacing} (ht : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    (j : I → Fin 2) (hg : ∀ i, Ahead (g i)) (hF : Continuous F)
    (hb : ∃ C : ℝ, ∀ x, |F x| ≤ C) :
    0 ≤ ∫ ω, observe j g F ω * observe j (reflect 0 ∘ g) F ω ∂μ.toMeasure := by
  obtain ⟨C, hC⟩ := hb
  let B : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => observe j g F ω * observe j (reflect 0 ∘ g) F ω)
    ((continuous_observe j g hF).mul (continuous_observe j _ hF)) (C * C) fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
  exact ge_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht B)
    fun k => lattice_nonneg hν hS z (a k) j hg hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Reflection
end
