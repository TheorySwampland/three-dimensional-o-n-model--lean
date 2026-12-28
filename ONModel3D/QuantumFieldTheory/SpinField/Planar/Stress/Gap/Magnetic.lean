module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Start.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Uniform

/-!
# Recognition of cubic templates by magnetic probes

Only limits with a single leading tensor are relevant for visibility.
The observer below is computed from the magnetic kernel at every order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {m : ℕ}

/-- The cubic meter is normalized even when the observation radius
and the local lattice radius grow at different rates. -/
theorem magneticProbe_ray (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (c : Part) {t : ℝ} (ht : 0 < t) :
    t ^ 3 * probePrefactor Δ c *
      (target (magneticProbe K Δ B) c ![0, 0] (rayConfig c t) /
        K 2 ![0, 0] (rayConfig c t)) = -1 := by
  have he : Sum.inl (β := Tensor) ∘ ![(0 : Fin 2), 0] = ![.inl 0, .inl 0] := by
    funext i
    fin_cases i <;> rfl
  have hv := Shear.single_of_scaling hν hS h (polarization c) B ![0, 0]
    (p := (0, rayConfig c t)) (rayConfig_injective c ht)
  rw [he] at hv
  have hr := Start.scaled_response_of_four hν hS h hB hb (Inversion.highModes hν hS h) c ht
  have hu := (hv.div_const (K 2 ![0, 0] (rayConfig c t))).const_mul
    (-(t ^ 3 * probePrefactor Δ c))
  have hw := tendsto_nhds_unique hu hr
  rw [neg_mul, neg_eq_iff_eq_neg] at hw
  rw [magneticProbe_target]
  exact hw

theorem single_of_magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Single K Δ B (magneticProbe K Δ B) where
  magnetization n l y _ := congrFun (magneticProbe_spin K Δ B n l) y
  continuous c _ l _ hy := magneticProbe_continuousAt hν hS h B c l hy
  uniform c _ l J d hd := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (magneticProbe_uniform hν hS h B c l J)
      d hd] with t ht y hy
    rw [← Real.dist_eq, dist_comm]
    exact ht y hy
  ray c _ ht := magneticProbe_ray hν hS h hB hb c ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
