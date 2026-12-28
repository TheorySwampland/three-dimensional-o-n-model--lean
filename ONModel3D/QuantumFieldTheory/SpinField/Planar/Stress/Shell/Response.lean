module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Magnetic

/-!
# Calibrated opening bounds using only the measured shear

The normalization of the antipodal response uses the nonzero shear
limit. Control of the free shell is established independently and for
all real values of the normalization parameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem bounded_cubes (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (c : Part) : Gap.BoundedCubes Δ B z c :=
  magnetic_cube hν hS h ht c

theorem magnetic_standard (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (c : Part) : ∃ A, Gap.Standard ν z (Gap.magneticProbe K Δ B) c A :=
  (bounded_cubes hν hS h ht B c).standard_of_single hν hS h
    (Gap.single_of_magnetic hν hS h hB hb)

theorem magnetic_identified (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    {c : Part} {p : ℝ} (hv : Gap.Visible ν z (Gap.magneticProbe K Δ B) c p) :
    ∃ A, Gap.Identified ν (Gap.magneticTests z) Δ c p A := by
  obtain ⟨A, ha⟩ := magnetic_standard hν hS h ht hB hb c
  have hs := Gap.single_of_magnetic hν hS h hB hb
  exact ⟨A, hv.identified_of_ray ha hν hS h
    (fun h' => hs.continuous c _ (Gap.rayConfig_injective c h')) (hs.ray c)⟩

/-- The same constant is valid for all requested accuracies and both
polarizations. Neither a mixed kernel nor a comparison theorem is assumed. -/
theorem magnetic_start (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hε : 0 ≤ ε) : ∃ F, ∀ c, TemplateStart ν Δ B z c ε F := by
  have hr := Start.response_of_four hν hS h hB hb (Inversion.highModes hν hS h)
  refine common_template_start fun c => ?_
  obtain ⟨A, _, ha⟩ := magnetic_prediction (B := B) hν hS h ht c hε
  exact ⟨A, templateStart_of_prediction (Eventually.of_forall ha)
    (template_antipodal_start_of_response hν hS h hr c)⟩

theorem calibrated_of_magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hε : 0 < ε) {C : ℝ} (hf : ∀ c, FiniteComparison ν Δ c ε C) :
    ∃ D, Calibrated ν Δ B z D := by
  obtain ⟨_, hs⟩ := magnetic_start hν hS h ht hB hb hε.le
  exact exists_calibrated_of_comparison hε hf hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
