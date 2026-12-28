module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Equality
import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Extension to bounded cylinder observables

Internal averaging extends the signed matrix coefficient from scalars to
all bounded Borel cylinder functions. Its original wall density still
represents the extended functional. The exterior filling of the free law
is used only outside the support of both factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian StatisticalMechanics MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open Construction (freeCube)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {X Y : Observable} {n : ℕ}

/-- Right invariance of Haar measure gives invariance under rotating the observable. -/
theorem internalAverage_comp (X : Observable) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    internalAverage (X ∘ rotateConfig O) = internalAverage X := by
  funext σ
  let u : SpinGroup 2 := (Unitary.linearIsometryEquiv.symm O)⁻¹
  have he (g : SpinGroup 2) :
      rotateConfig (spinAction (g * u)) σ =
        rotateConfig O (rotateConfig (spinAction g) σ) := by
    funext i
    apply Subtype.ext
    change spinAction (g * u) (σ i).val = O (spinAction g (σ i).val)
    rw [spinAction, mul_inv_rev, map_mul,
      show Unitary.linearIsometryEquiv u⁻¹ = O by simp [u]]
    rfl
  have hi := integral_mul_right_eq_self (μ := (uniformGroup 2).toMeasure)
    (fun g => X (rotateConfig (spinAction g) σ)) u
  simp only [he] at hi
  exact hi

theorem IsCylinderProbe.rotate (h : IsCylinderProbe X) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    IsCylinderProbe (X ∘ rotateConfig O) := by
  obtain ⟨⟨hm, M, hM⟩, r, hr⟩ := h
  refine ⟨⟨hm.comp (rotateConfig O).measurable, M, fun _ => hM _⟩, r, ?_⟩
  intro σ τ e
  apply hr
  intro i hi
  change rotatePoint O (σ i) = rotatePoint O (τ i)
  rw [e i hi]

theorem integral_freeCube_rotate (hX : Measurable X) (hx : DependsOn X (box n : Set Site))
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    (∫ σ, X (rotateConfig O σ) ∂(freeCube n).toMeasure) = ∫ σ, X σ ∂(freeCube n).toMeasure := by
  let Λ := box (4 * n)
  let τ := exterior (N := 2) 0
  have hd : DependsOn X (Λ : Set Site) := dependsOn_box_mono (by omega : n ≤ 4 * n) hx
  have hf (η : Pattern 2 Λ) :
      X (rotateConfig O (fillRegion Λ τ η)) =
        X (fillRegion Λ τ (rotatePattern O Λ η)) := by
    rw [← rotate_fill]
    apply hd
    intro x hx'
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx')]
  have hm : Measurable (fun σ => X (rotateConfig O σ)) := hX.comp (rotateConfig O).measurable
  rw [freeCube, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable hX.aestronglyMeasurable,
    integral_patternLaw, integral_patternLaw]
  have he := rotate_expectation O betaChi Λ 0 (fun η => X (fillRegion Λ τ η))
  have h0 : O ∘ (0 : Site → SpinSpace 2) = 0 := by ext x; simp
  rw [h0] at he
  exact (congrArg (finiteExpectation betaChi Λ 0) (funext hf)).trans he.symm

theorem integral_freeCube_internalAverage (hX : IsBoundedObservable X)
    (hx : DependsOn X (box n : Set Site)) :
    (∫ σ, internalAverage X σ ∂(freeCube n).toMeasure) =
      ∫ σ, X σ ∂(freeCube n).toMeasure := by
  rw [integral_internalAverage hX]
  simp only [integral_freeCube_rotate hX.1 hx, integral_const, probReal_univ, one_smul]

theorem integral_freeCube_scalar_mul (hY : IsScalarProbe Y)
    (hy : DependsOn Y (box n : Set Site)) (hX : IsBoundedObservable X)
    (hx : DependsOn X (box n : Set Site)) :
    (∫ σ, Y σ * internalAverage X σ ∂(freeCube n).toMeasure) =
      ∫ σ, Y σ * X σ ∂(freeCube n).toMeasure := by
  have hs : DependsOn (fun σ => Y σ * X σ) (box n : Set Site) := by
    intro σ τ e
    dsimp only
    rw [hy e, hx e]
  have h := integral_freeCube_internalAverage (hY.bounded.mul hX) hs
  rw [internalAverage_mul hY] at h
  exact h

/-- The signed response of a general local observable includes the internal average. -/
def signedResponse (D : Calibration) (c : Part) (X : Observable) : Tensor :=
  dualTensor D c (internalAverage X)

theorem signedResponse_of_scalar (D : Calibration) (c : Part) (hX : IsScalarProbe X) :
    signedResponse D c X = dualTensor D c X := by
  rw [signedResponse, hX.internalAverage_eq]

theorem signedResponse_invariant (D : Calibration) (c : Part) (X : Observable)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    signedResponse D c (X ∘ rotateConfig O) = signedResponse D c X := by
  rw [signedResponse, signedResponse, internalAverage_comp]

theorem IsWallDensity.represents_cylinder {c : Part} {L : Observable → Tensor}
    {d : SpinConfiguration 2 → Tensor} (hd : IsWallDensity c L n d)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box n : Set Site)) (i j : Fin 3) :
    L (internalAverage X) i j = ∫ σ, d σ i j * X σ ∂(freeCube n).toMeasure := by
  have hc : IsCylinderProbe X := ⟨hX, n, hx⟩
  rw [hd.represents _ hc.internalAverage (internalAverage_dependsOn hx),
    integral_freeCube_scalar_mul (hd.scalar i j) (hd.dependsOn_entry i j) hX hx]

theorem IsWallDensity.compatible_cylinder {c : Part} {L : Observable → Tensor} {m : ℕ}
    {d d' : SpinConfiguration 2 → Tensor} (hd : IsWallDensity c L n d)
    (hd' : IsWallDensity c L m d') (hX : IsBoundedObservable X)
    (hx : DependsOn X (box (min n m) : Set Site)) (i j : Fin 3) :
    (∫ σ, d σ i j * X σ ∂(freeCube n).toMeasure) =
      ∫ σ, d' σ i j * X σ ∂(freeCube m).toMeasure := by
  rw [← hd.represents_cylinder hX (dependsOn_box_mono (min_le_left _ _) hx),
    ← hd'.represents_cylinder hX (dependsOn_box_mono (min_le_right _ _) hx)]

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

theorem signedResponse_linear (h : Calibrated ν Δ B z D) (c : Part)
    (hX : IsCylinderProbe X) (hY : IsCylinderProbe Y) (a b : ℝ) :
    signedResponse D c (a • X + b • Y) = a • signedResponse D c X + b • signedResponse D c Y := by
  rw [signedResponse, internalAverage_linear hX.1 hY.1,
    h.dualTensor_linear c hX.internalAverage hY.internalAverage]
  rfl

theorem signedResponse_rotate (h : Calibrated ν Δ B z D) (c : Part)
    (hX : IsCylinderProbe X) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    signedResponse D c (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) =
      cubeMatrix π s * signedResponse D c X * (cubeMatrix π s).transpose := by
  rw [signedResponse, internalAverage_reindex, h.dualTensor_rotate c hX.internalAverage]
  rfl

theorem signedResponse_gibbsAverage (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) (c : Part) (hX : IsCylinderProbe X) (Λ : Finset Site) :
    signedResponse D c (gibbsAverage Λ X) = signedResponse D c X := by
  rw [signedResponse, internalAverage_gibbsAverage hX.1, h.dualTensor_gibbsAverage hν c hX.internalAverage]
  rfl

theorem signedResponse_reference (h : Calibrated ν Δ B z D) (c : Part)
    {A : Tensor} (hA : A.IsSymm) :
    signedResponse D c (template Δ B z (D.base c) A) = tracelessComponent A c := by
  rw [signedResponse_of_scalar _ _ (template_scalar _ _ _ _ _), h.dualTensor_reference c hA]

end Calibrated
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
