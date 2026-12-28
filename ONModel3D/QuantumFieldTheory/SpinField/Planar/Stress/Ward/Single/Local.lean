module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Leading

/-! Pure magnetic Ward actions from the shear calibration. No stress
correlation of order two or higher is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry
open Critical.Interaction hiding radius
open Shear.Single (ordered ordered_spin splitting)
open Scaling NonGaussian Insertion.Wick QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {n j k : ℕ} {u x : Point 2} {y : Config 2 n} {A : Tensor}

theorem translationLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Translation (ordered K Δ B) K := by
  have hG : ∀ m (l : Fin m → Fin 2) (w : Config 2 m), Function.Injective w →
      magneticExtension K m (.inl ∘ l) w = K m l w :=
    fun m l w _ => congrFun (magneticExtension_spin K m l) w
  have hc := magneticExtension_conformal hν hS h
  have hb := Insertion.Radial.boundedOrbit hν hS h hG hc
  have hv : Conserved K Δ B := conserved hν hS h B
  have hg := fields hν hS h hv
  have hu := ordered_control hν hS h B hv
  have hi := hg.interior (ordered_leading hν hS h hB hl) hu
  have hr : Recentered (ordered K Δ B) := by
    intro m x y l i hd A
    exact recenter_ordered hν hS h B l i hd A
  obtain ⟨R⟩ := exists_representation hν hS h B
  exact R.translation hg (Shear.Single.primary hν hS h B) hr hc hG hb hi
    (by linarith [h.upper])

theorem affineLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    AffineLimit (ordered K Δ B) K Δ := by
  have hv : Conserved K Δ B := conserved hν hS h B
  exact (fields hν hS h hv).affine (translationLaw hν hS h hB hl)
    (ordered_leading hν hS h hB hl) (ordered_control hν hS h B hv)
    (fun m l y hy => (h.analytic m l y hy).contDiffAt)

theorem localLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    LocalLaw (ordered K Δ B) K Δ := by
  have hv : Conserved K Δ B := conserved hν hS h B
  intro _ l _ _ _ _ hy
  exact (fields hν hS h hv).localLaw (affineLaw hν hS h hB hl)
    (ordered_quadratic hν hS h B hv) l hy

theorem legLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Fixed.Gap.Visitor.LegLaw Δ K (Fixed.Gap.Visitor.pure K Δ B) :=
  LocalLaw.leg (localLaw hν hS h hB hl) (fields hν hS h (conserved hν hS h B))

theorem boundaryLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    HasBoundaryLimit (ordered K Δ B) K Δ := by
  have hv : Conserved K Δ B := conserved hν hS h B
  exact (fields hν hS h hv).boundary_limit (affineLaw hν hS h hB hl)
    (ordered_quadratic hν hS h B hv)

theorem ScaledBound.control {G : ScalarStressKernel 2 (Fin 2)}
    (hs : ScaledBound G) : UnitControl G := by
  intro m l i a b L hL hd
  obtain ⟨j, hj⟩ := (apart_eventually hL hd).exists
  choose C hC using fun t => hs j l i t b
  obtain ⟨D, _, hD⟩ := exists_gate_bound
  let c := (∑ t, C t * D) * 2
  have hi : Integrable (unitShell.indicator (fun _ => c)) :=
    (integrableOn_const unitShell_compact.measure_lt_top.ne).integrable_indicator
      unitShell_compact.measurableSet
  refine ⟨_, hi, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk y hy u
  by_cases hu : u ∈ unitShell
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, affineDensity, abs_mul]
    have hsum : |∑ t, scaledEntry G l y i t b k u * unitPartial t u| ≤ ∑ t, C t * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      have hc := hC t k hk y (hj y hy) u hu
      have hh : |unitPartial t u| ≤ D := by
        simpa only [unitPartial, width, pow_zero, inv_one, div_one] using (hD 0 0 u t)
      exact mul_le_mul hc hh (abs_nonneg _) ((abs_nonneg _).trans hc)
    refine mul_le_mul hsum ?_ (abs_nonneg _) ((abs_nonneg _).trans hsum)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm u a).trans (unitShell_bounds hu).2.1
  simp only [affineDensity_off G l y i a b k hu, norm_zero, Set.indicator_of_notMem hu, le_refl]

theorem Representation.local_zero {G H : ScalarStressKernel 2 (Fin 2)}
    (R : Representation H G Δ) (hg : Fields G)
    (hp : G.IsPrimary (fun _ => Δ)) (hr : Recentered G)
    (hc : H.IsConformal (fun _ => Δ)) (hb : Insertion.Radial.BoundedOrbit H Δ)
    (hΔ : Δ < 1) (hl : Leading G (fun _ _ _ => 0) Δ) (hs : ScaledBound G) :
    LocalLaw G (fun _ _ _ => 0) Δ := by
  have hu := hs.control
  have hq := R.translation_zero hg hp hr hc hb (hg.interior hl hu) hΔ
  have hm : MagneticSmooth (fun _ _ _ => 0) := fun _ _ _ _ => contDiffAt_const
  intro _ l _ _ _ _ hy
  exact hg.localLaw (hg.affine hq hl hu hm) hs.quadratic l hy

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
