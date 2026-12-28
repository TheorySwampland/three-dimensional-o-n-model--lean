module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Vacuum

/-!
# The first three states

Below the magnetic energy only the vacuum survives. At the cutoff
the two spin components supply the other two orthonormal vectors.
Both statements concern the radial band defined by backward orbits.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Stress.Geometry Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Vacuum

theorem fixed_test (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : Eigen (magneticExtension K) Δ 0 x) (a : Word) :
    ⟪x,vector (magneticExtension K) Δ a⟫_ℝ = moment K a * ⟪x,unit K Δ⟫_ℝ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have ht := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (limit hν hS h a)
  rw [real_inner_smul_right] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [Layer.eventually_unit] with s hs
  rw [← flow_symm hc hb hs,hx s hs,Real.rpow_zero,one_smul]

theorem fixed_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (x : Space (magneticExtension K) Δ) :
    Eigen (magneticExtension K) Δ 0 x ↔ x = ⟪x,unit K Δ⟫_ℝ • unit K Δ := by
  constructor
  · intro hx
    apply inner_vector_ext
    intro a
    rw [fixed_test hν hS h hx a,real_inner_smul_left,fixed_test hν hS h (fixed hν hS h) a,
      self hν hS h, mul_one,mul_comm]
  intro he t ht
  rw [he, map_smul,fixed hν hS h t ht,smul_comm]

theorem magnet_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (i : Fin 2) :
    ⟪Magnet.state K Δ i,unit K Δ⟫_ℝ = 0 :=
  even_orthogonal hν hS h (Magnet.eigen hν hS h i) emptyWord ⟨0,rfl⟩

theorem decompose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : x ∈ Band (magneticExtension K) Δ Δ) :
    x = ⟪x,unit K Δ⟫_ℝ • unit K Δ + Magnet.projection K Δ x := by
  have he := (fixed_iff hν hS h _).mp (Magnet.split hν hS h hx)
  have hz : ⟪Magnet.projection K Δ x,unit K Δ⟫_ℝ = 0 := by
    simp only [Magnet.projection,sum_inner,real_inner_smul_left,magnet_zero hν hS h,
      mul_zero,Finset.sum_const_zero]
  rw [inner_sub_left,hz,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

def frame (K : Kernel 2) (Δ : ℝ) : Fin 3 → Space (magneticExtension K) Δ :=
  Fin.cons (unit K Δ) (Magnet.state K Δ)

theorem orthonormal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Orthonormal ℝ (frame K Δ) := by
  have hz (i) : ⟪unit K Δ,Magnet.state K Δ i⟫_ℝ = 0 :=
    (real_inner_comm ..).trans (magnet_zero hν hS h i)
  refine orthonormal_iff_ite.mpr fun i j => ?_
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [ite_eq_left rfl]; exact self hν hS h
    | succ j => rw [ite_eq_right (Fin.succ_ne_zero j).symm]; exact hz j
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [ite_eq_right (Fin.succ_ne_zero i)]; exact magnet_zero hν hS h i
    | succ j =>
      simp only [frame,Fin.cons_succ,Fin.succ_inj,Magnet.inner hν hS h]

theorem band_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Band (magneticExtension K) Δ Δ = Submodule.span ℝ (Set.range (frame K Δ)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [decompose hν hS h hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ,?_⟩))
    · exact Submodule.subset_span ⟨0,by simp [frame]⟩
    · simp [frame]
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero =>
    simpa only [frame,Fin.cons_zero] using!
      (band_mono (by linarith only [h.lower] : 0 ≤ Δ) (fixed hν hS h).band)
  | succ i =>
    simpa only [frame,Fin.cons_succ] using! (Magnet.eigen hν hS h i).band

theorem finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    FiniteDimensional ℝ (Band (magneticExtension K) Δ Δ) := by
  rw [band_eq hν hS h]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem band_dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Module.finrank ℝ (Band (magneticExtension K) Δ Δ) = 3 := by
  rw [band_eq hν hS h,finrank_span_eq_card (orthonormal hν hS h).linearIndependent,
    Fintype.card_fin]

theorem below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {p : ℝ} (hp : p < Δ) {x : Space (magneticExtension K) Δ}
    (hx : x ∈ Band (magneticExtension K) Δ p) :
    x = ⟪x,unit K Δ⟫_ℝ • unit K Δ :=
  (fixed_iff hν hS h _).mp (Magnet.below hν hS h hp hx)

end Vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
