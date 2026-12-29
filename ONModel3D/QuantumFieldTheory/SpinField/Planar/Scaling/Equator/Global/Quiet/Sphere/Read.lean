module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
import Mathlib.Tactic.Ring

/-! Construct the constant hemispherical insertion in the original
probability space. Only the first component is sourced. The multiplier
fixes the two-point amplitude without changing the reflecting record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Recovery.Strong.Magnetic (info)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

def read (c Δ : ℝ) (n : ℕ) (ω : Field 2) : ℝ :=
  (c • ω) (componentTest 0 (test (3-Δ) n))

theorem read_future (c Δ : ℝ) (n : ℕ) : Measurable[info future] (read c Δ n) := by
  let g := fun _ : Point 2 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have ht := (valid (3-Δ) n).1.smul_right (f' := g)
  have hs := (tsupport_smul_subset_left ⇑(test (3-Δ) n) g).trans (support (3-Δ) n)
  exact measurable_const.mul (Recovery.Strong.Magnetic.evaluate
    (f := componentTest 0 (test (3-Δ) n)) ht hs)

theorem read_measurable (c Δ : ℝ) (n : ℕ) : Measurable (read c Δ n) :=
  (read_future c Δ n).mono (Recovery.Strong.Magnetic.info_le _) le_rfl

theorem scale_law (μ : FieldLaw 2) (c : ℝ) :
    MeasurePreserving (fun ω => c • ω) μ.toMeasure
      (μ.map fun ω => c • ω).toMeasure :=
  ⟨(continuous_const_smul _).measurable,by rw [ProbabilityMeasure.toMeasure_map]⟩

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)

include hu in
theorem read_mem (n : ℕ) : MemLp (read c Δ n) 2 μ.toMeasure := by
  rw [memLp_two_iff_integrable_sq (read_measurable _ _ _).aestronglyMeasurable]
  simp only [sq]
  exact (scale_law μ c).integrable_comp_of_integrable
    (hu 0 0 (test (3-Δ) n) (test (3-Δ) n)).2.1

def sample (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (n : ℕ) :
    Lp ℝ 2 μ.toMeasure := (read_mem hu n).toLp _

theorem sample_ae (n : ℕ) : ⇑(sample hu n) =ᵐ[μ.toMeasure] read c Δ n :=
  (read_mem hu n).coeFn_toLp

theorem sample_inner (m n : ℕ) :
    ⟪sample hu m,sample hu n⟫_ℝ = ∫ x, pair Δ m n x := by
  rw [L2.inner_def]
  have hi := hu 0 0 (test (3-Δ) m) (test (3-Δ) n)
  simp only [ite_true] at hi
  refine Eq.trans ?_ hi.2.2
  have h := hi.2.1.aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map] at h ⊢
  erw [integral_map (scale_law μ c).measurable.aemeasurable h]
  refine integral_congr_ae ?_
  filter_upwards [sample_ae hu m,sample_ae hu n] with ω ha hb
  rw [Real.inner_apply,ha,hb]
  rfl

theorem sample_cauchy (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) : CauchySeq (sample hu) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
  have ht := ((pair_limit hΔ h₁ h₁).sub
    ((pair_limit hΔ h₁ h₂).const_mul 2)).add (pair_limit hΔ h₂ h₂)
  rw [show variance Δ - 2 * variance Δ + variance Δ = 0 by ring] at ht
  have hd : Tendsto (fun ij : ℕ × ℕ => dist (sample hu ij.1) (sample hu ij.2) ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    refine ht.congr fun i => ?_
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, sample_inner,sample_inner,sample_inner]
  simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hd.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
