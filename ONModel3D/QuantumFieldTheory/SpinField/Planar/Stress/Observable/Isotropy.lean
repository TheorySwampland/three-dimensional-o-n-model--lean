module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder

/-!
# Symmetries of a signed response on the full cylinder domain

The response is linear before imposing internal invariance on the input.
Averaging is a contraction for local first moments on the free cube, so
the density bound retains exactly the same growth loss.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Construction (freeCube HasDualBound)

variable {X Y U : Observable} {n : ℕ} {c : Part} {L : Observable → Tensor}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B δ : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

theorem IsBoundedObservable.abs (hX : IsBoundedObservable X) :
    IsBoundedObservable (fun σ => |X σ|) := by
  obtain ⟨C, hC⟩ := hX.2
  exact ⟨continuous_abs.measurable.comp hX.1, C,
    fun σ => (abs_abs _).le.trans (hC σ)⟩

theorem integral_internalAverage_abs_le (hX : IsBoundedObservable X)
    (hx : DependsOn X (box n : Set Site)) :
    (∫ σ, |internalAverage X σ| ∂(freeCube n).toMeasure) ≤
      ∫ σ, |X σ| ∂(freeCube n).toMeasure := by
  have hdep : DependsOn (fun σ => |X σ|) (box n : Set Site) :=
    fun _ _ e => congrArg abs (hx e)
  rw [← integral_freeCube_internalAverage hX.abs hdep]
  exact integral_mono (hX.internalAverage.abs.integrable _) (hX.abs.internalAverage.integrable _)
    fun _ => abs_integral_le_integral_abs

theorem integral_mul_internalAverage_swap (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hY : IsBoundedObservable Y) (hX : IsBoundedObservable X) :
    (∫ σ, Y σ * internalAverage X σ ∂μ.toMeasure) =
      ∫ g, ∫ σ, Y σ * X (rotateConfig (spinAction g) σ) ∂μ.toMeasure ∂(uniformGroup 2).toMeasure := by
  obtain ⟨C, hC⟩ := hX.2
  obtain ⟨M, hM⟩ := hY.2
  have hm := (hY.1.comp measurable_snd).mul (hX.1.comp (continuous_group_config 2).measurable)
  simp only [internalAverage, ← integral_const_mul]
  symm
  refine integral_integral_swap (f := fun g σ => Y σ * X (rotateConfig (spinAction g) σ))
    (Integrable.of_bound hm.aestronglyMeasurable (M * C) (.of_forall fun p => ?_))
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hM p.2))

/-- A signed response on all bounded cylinder observations. -/
structure IsCylinderDual (c : Part) (U : Observable) (L : Observable → Tensor) : Prop where
  linear : ∀ {X Y : Observable}, IsCylinderProbe X → IsCylinderProbe Y → ∀ a b : ℝ,
    L (a • X + b • Y) = a • L X + b • L Y
  invariant : ∀ {X}, IsCylinderProbe X → ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2,
    L (X ∘ rotateConfig O) = L X
  symmetric : ∀ {X}, IsCylinderProbe X → (L X).IsSymm
  component : ∀ {X}, IsCylinderProbe X → tracelessComponent (L X) c = L X
  rotate : ∀ {X}, IsCylinderProbe X → ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    L (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) =
      cubeMatrix π s * L X * (cubeMatrix π s).transpose
  gibbs : ∀ {X}, IsCylinderProbe X → ∀ Λ : Finset Site, L (gibbsAverage Λ X) = L X
  normalized : L U = polarization c

/-- First-moment bound on the entire cylinder domain. -/
def HasCylinderDensityBound (L : Observable → Tensor) (δ : ℝ) : Prop :=
  ∀ i j, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X, IsBoundedObservable X →
    DependsOn X (box n : Set Site) →
      |L X i j| ≤ C * (n : ℝ) ^ (3 + δ) * ∫ σ, |X σ| ∂(freeCube n).toMeasure

theorem IsCylinderDual.restrict (h : IsCylinderDual c U L) : IsTensorDual c U L where
  linear hX hY := h.linear hX.cylinder hY.cylinder
  symmetric hX := h.symmetric hX.cylinder
  component hX := h.component hX.cylinder
  rotate hX := h.rotate hX.cylinder
  gibbs hX := h.gibbs hX.cylinder
  normalized := h.normalized

theorem HasCylinderDensityBound.restrict (hb : HasCylinderDensityBound L δ) :
    HasLocalDensityBound L δ := by
  intro i j
  obtain ⟨C, hC, h⟩ := hb i j
  exact ⟨C, hC, h.mono fun _ hn X hX => hn X hX.bounded⟩

theorem Calibrated.isCylinderDual (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) (c : Part) :
    IsCylinderDual c (template Δ B z (D.base c) (polarization c)) (signedResponse D c) where
  linear hX hY := h.signedResponse_linear c hX hY
  invariant _ := signedResponse_invariant D c _
  symmetric _ := dualTensor_symmetric _ _ _
  component hX := h.dualTensor_component c hX.internalAverage
  rotate hX := h.signedResponse_rotate c hX
  gibbs hX := h.signedResponse_gibbsAverage hν c hX
  normalized := (h.signedResponse_reference c (polarization_symm c)).trans
    (tracelessComponent_polarization c)

theorem Calibrated.signedResponse_density_bound (h : Calibrated ν Δ B z D)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (hδ : 0 < δ) :
    HasCylinderDensityBound (signedResponse D c) δ := by
  intro i j
  obtain ⟨C, hC, hbound⟩ := h.dualTensor_density_bound hb hδ i j
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn X hX hx
  have hc : IsCylinderProbe X := ⟨hX, n, hx⟩
  exact (hn _ hc.internalAverage (internalAverage_dependsOn hx)).trans
    (mul_le_mul_of_nonneg_left (integral_internalAverage_abs_le hX hx) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
