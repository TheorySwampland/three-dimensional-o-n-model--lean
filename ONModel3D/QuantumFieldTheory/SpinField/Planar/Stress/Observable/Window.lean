module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Integrability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A continuous signed density on each finite pattern space

Apply the signed response directly to the conditional Gibbs density.
The exterior configurations needed by this kernel live in one fixed
finite neighborhood. The restriction of the response to that space
is continuous, so it commutes with the integral over interior patterns.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics Filter MeasureTheory

variable {Λ : Finset Site} {X U : Observable} {c : Part} {L : Observable → Tensor} {δ : ℝ}

namespace SignedWindow

/-- Regard a continuous kernel as a continuous family of functions on an exterior pattern. -/
def kernelOn {A B E : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] [LocallyCompactSpace E] {p : A → B → ℝ}
    (hp : Continuous p.uncurry) {f : E → A} (hf : Continuous f) : C(B, C(E, ℝ)) :=
  ContinuousMap.curry ⟨fun x => p (f x.2) x.1,
    hp.comp ((hf.comp continuous_snd).prodMk continuous_fst)⟩

/-- For each interior pattern, the continuous function of the spins in
its neighborhood given by the normalized conditional density. -/
def kernel (Λ : Finset Site) :
    C(Pattern 2 Λ, C(Pattern 2 (neighborhood Λ), ℝ)) :=
  kernelOn (continuous_criticalDensity Λ) (continuous_fill (neighborhood Λ) (exterior (N := 2) 0))

theorem observe_kernel (Λ : Finset Site) (η : Pattern 2 Λ) (σ : SpinConfiguration 2) :
    observe (kernel Λ η) σ = conditionalDensity betaChi Λ σ η := by
  exact conditionalDensity_dependsOn Λ η (x := fillRegion (neighborhood Λ) (exterior 0)
    (fun i => σ i.val)) (y := σ) (fun x hx =>
      dite_eq_left (show x ∈ neighborhood Λ from hx))

/-- Signed density on a finite window relative to independent uniform spins. -/
def density (L : Observable → Tensor) (Λ : Finset Site) (η : Pattern 2 Λ) : Tensor :=
  L (observe (kernel Λ η))

theorem integrable_weighted_kernel (hX : IsBoundedObservable X) (Λ : Finset Site) :
    Integrable (fun η => X (fillRegion Λ (exterior 0) η) • kernel Λ η) (reference 2 Λ) := by
  obtain ⟨hX, C, hC⟩ := hX
  refine Integrable.of_bound
    (((hX.comp (continuous_fill Λ (exterior 0)).measurable).aestronglyMeasurable).smul
      (kernel Λ).continuous.aestronglyMeasurable)
    (C * ‖kernel Λ‖) (.of_forall fun η => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hC _) ((kernel Λ).norm_coe_le_norm η)
    (norm_nonneg _) ((abs_nonneg _).trans (hC (exterior 0)))

theorem observe_integral_kernel (hX : IsBoundedObservable X) (hx : DependsOn X (Λ : Set Site)) :
    (observe (∫ η, X (fillRegion Λ (exterior 0) η) • kernel Λ η ∂reference 2 Λ) : Observable) =
      gibbsAverage Λ X := by
  funext σ
  rw [gibbsAverage_density hX.1 hx]
  change (∫ η, X (fillRegion Λ (exterior 0) η) • kernel Λ η ∂reference 2 Λ)
    (fun i => σ i.val) = _
  rw [ContinuousMap.integral_apply (integrable_weighted_kernel hX Λ)]
  exact integral_congr_ae (.of_forall fun η =>
    congrArg (X (fillRegion Λ (exterior 0) η) * ·) (observe_kernel Λ η σ))

end SignedWindow

namespace IsCylinderDual

open SignedWindow

theorem local_form (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (Λ : Finset Site) (i j : Fin 3) :
    ∃ T : C(Pattern 2 Λ, ℝ) →L[ℝ] ℝ, ∀ F, T F = L (observe F) i j := by
  obtain ⟨T, ht⟩ := h.shifted_form hb Λ 0 i j
  have he : shift (N := 2) 0 = id := by funext σ x; simp [shift]
  simp only [he, Function.comp_id] at ht
  exact ⟨T, ht⟩

theorem continuous_density (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (Λ : Finset Site) (i j : Fin 3) : Continuous (fun η => density L Λ η i j) := by
  obtain ⟨T, ht⟩ := h.local_form hb (neighborhood Λ) i j
  simp only [density, ← ht]
  exact T.continuous.comp (kernel Λ).continuous

theorem density_represents (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (hX : IsCylinderProbe X) (hx : DependsOn X (Λ : Set Site)) (i j : Fin 3) :
    L X i j = ∫ η, X (fillRegion Λ (exterior 0) η) * density L Λ η i j ∂reference 2 Λ := by
  obtain ⟨T, ht⟩ := h.local_form hb (neighborhood Λ) i j
  have he := T.integral_comp_comm (integrable_weighted_kernel hX.1 Λ)
  rw [ht, observe_integral_kernel hX.1 hx, h.gibbs hX] at he
  refine he.symm.trans (integral_congr_ae (.of_forall fun η => ?_))
  exact (T.map_smul (X (fillRegion Λ (exterior 0) η)) (kernel Λ η)).trans
    (congrArg (X (fillRegion Λ (exterior 0) η) * ·) (ht (kernel Λ η)))

end IsCylinderDual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
