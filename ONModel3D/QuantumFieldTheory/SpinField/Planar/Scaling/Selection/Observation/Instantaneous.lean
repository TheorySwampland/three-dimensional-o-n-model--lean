module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Stationary

/-! Infinitesimal tests at one cluster law. The separated observations
control the homogeneous moments away from contact. A single family of
dilates of the reference pair detects the remaining normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian MeasureTheory
open FirstZero.Ball (RealWord)
open Equator.Law (scales_of_separated)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem homogeneous_separated
    (h : ∀ i : Separate.Test, variation μ i.l i.f = -(i.n : ℝ) * Δ * Separate.read i μ)
    (r : Spacing) (i : Separate.Test) :
    RealWord μ i.l (Dilation.probe r ∘ i.f) = (r.val ^ (Δ - 3)) ^ i.n * Separate.read i μ :=
  homogeneous_word hν hS hp hμ Δ i.l i.f (fun u => h (pull (Dilation.space u) i)) r

theorem homogeneous_of_response_zero (h : ∀ i, response i p μ = 0)
    (r : Spacing) (i : Separate.Test) :
    RealWord μ i.l (Dilation.probe r ∘ i.f) =
      (r.val ^ (-rate μ p - 3)) ^ i.n * Separate.read i μ := by
  refine homogeneous_separated hν hS hp hμ (Δ := -rate μ p) (fun j => ?_) r i
  rw [neg_mul_neg]
  exact sub_eq_zero.mp (h j)

theorem homogeneous_probe
    (h : ∀ r, rate μ (Dilation.probe r p) = -Δ * variance μ (Dilation.probe r p))
    (r : Spacing) :
    (∫ ω, (ω (componentTest 0 (Dilation.probe r p))) ^ 2 ∂μ.toMeasure) =
      (r.val ^ (Δ - 3)) ^ 2 := by
  have hv : variance μ p = 1 := by
    simpa only [variance, RealWord, mixedMoment, Fin.prod_const] using!
      (cluster_unit hν hS hp hμ).2
  have hh (u : Spacing) :
      variation μ (fun _ => 0) (fun _ : Fin 2 => Dilation.probe u p) =
        -(↑(2 : ℕ) : ℝ) * Δ * variance μ (Dilation.probe u p) := by
    rw [variation_pair, h]
    push_cast
    ring
  have he := homogeneous_word hν hS hp hμ Δ (fun _ => 0) (fun _ : Fin 2 => p) hh r
  change variance μ (Dilation.probe r p) = _ * variance μ p at he
  rw [hv, mul_one] at he
  simpa only [variance, RealWord, mixedMoment, Fin.prod_const] using! he

theorem rate_test (hd : Scales μ Δ) (q : RealTest) :
    rate μ q = -Δ * variance μ q := by
  have h := variation_eq hν hS hp hμ hd (fun _ => 0) (fun _ : Fin 2 => q)
  rw [variation_pair] at h
  change 2 * rate μ q = -(↑(2 : ℕ) : ℝ) * Δ * variance μ q at h
  push_cast at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (h.trans (by ring))

/-- The two tests are imposed at the single input law. They involve
neither derivatives of that law nor quantification over other clusters. -/
theorem scales_iff_instantaneous :
    Scales μ Δ ↔
      (∀ i : Separate.Test, variation μ i.l i.f = -(i.n : ℝ) * Δ * Separate.read i μ) ∧
      ∀ r, rate μ (Dilation.probe r p) = -Δ * variance μ (Dilation.probe r p) := by
  constructor
  · exact fun hd => ⟨fun i => variation_eq hν hS hp hμ hd i.l i.f,
      fun r => rate_test hν hS hp hμ hd (Dilation.probe r p)⟩
  · rintro ⟨hw, hv⟩
    exact scales_of_separated hν hS hp hμ (homogeneous_probe hν hS hp hμ hv)
      (homogeneous_separated hν hS hp hμ hw)

/-- An equivalent criterion in terms of all labelled real moments. -/
theorem scales_iff_variation :
    Scales μ Δ ↔ ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
      variation μ l f = -(n : ℝ) * Δ * RealWord μ l f := by
  refine ⟨fun hd _ => variation_eq hν hS hp hμ hd, fun h => ?_⟩
  apply scales_of_separated hν hS hp hμ _ (homogeneous_separated hν hS hp hμ
    (fun i => h _ _))
  intro r
  have he := homogeneous_word hν hS hp hμ Δ (fun _ => 0) (fun _ : Fin 2 => p)
    (fun u => h _ _) r
  change variance μ (Dilation.probe r p) = _ * variance μ p at he
  have hv : variance μ p = 1 := by
    simpa only [variance, RealWord, mixedMoment, Fin.prod_const] using!
      (cluster_unit hν hS hp hμ).2
  rw [hv, mul_one] at he
  simpa only [variance, RealWord, mixedMoment, Fin.prod_const] using! he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
