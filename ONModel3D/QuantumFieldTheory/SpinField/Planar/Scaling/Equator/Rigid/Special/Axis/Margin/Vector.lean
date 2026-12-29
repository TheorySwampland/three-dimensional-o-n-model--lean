module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Limit

/-! Axial window vectors and their Gram formula in an isometric image of the joint spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory
open Critical.Rotation (EnergyPoint)
open Poisson (transform)
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Classical in
def vector (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (f : ℝ → ℝ) : E :=
  if h : MemLp (fun z => transform f z.1) 2 σ then J (h.toLp (fun z => transform f z.1)) else 0

open Classical in
def smearedVector (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (f : ℝ → ℝ) (n : ℕ) : E :=
  if h : MemLp (smearedTransform f n) 2 σ then J (h.toLp (smearedTransform f n)) else 0

theorem vector_gram (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (hσ : σ.map Prod.fst = τ)
    (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ⟪vector J f, vector J g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂τ := by
  have hfσ := joint_transform_memLp hσ hq hcap hf hfc
  have hgσ := joint_transform_memLp hσ hq hcap hg hgc
  have hfτ := transform_memLp hq hcap hf hfc
  have hgτ := transform_memLp hq hcap hg hgc
  have hmeas : AEStronglyMeasurable (fun x => conj (transform f x) * transform g x) τ :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hfτ.aestronglyMeasurable).mul
      hgτ.aestronglyMeasurable
  rw [vector, dite_eq_left hfσ, vector, dite_eq_left hgσ, LinearIsometry.inner_map_map, L2.inner_def, ← hσ,
    integral_map measurable_fst.aemeasurable (hσ.symm ▸ hmeas)]
  apply integral_congr_ae
  filter_upwards [hfσ.coeFn_toLp, hgσ.coeFn_toLp] with z hF hG
  rw [hF, hG, RCLike.inner_apply, mul_comm]

theorem smearedVector_tendsto (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hσ : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Tendsto (smearedVector J f) atTop (𝓝 (vector J f)) := by
  have h := joint_transform_memLp hσ hq hcap hf hfc
  have he (n : ℕ) : smearedVector J f n =
      J ((smearedTransform_memLp h n).toLp (smearedTransform f n)) := by
    rw [smearedVector, dite_eq_left (smearedTransform_memLp h n)]
  rw [vector, dite_eq_left h]
  exact ((J.continuous.tendsto _).comp (smearedTransform_tendsto h)).congr fun n => (he n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
