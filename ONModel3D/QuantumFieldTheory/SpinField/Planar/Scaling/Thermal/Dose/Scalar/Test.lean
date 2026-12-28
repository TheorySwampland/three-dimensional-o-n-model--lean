module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A real distant-bond test for the scalar channel. The test is
normalized using the actual transverse bond covariance, so it is
identically one on the centered nearest-neighbor bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open Critical Finset MeasureTheory NonGaussian Stress.Fixed
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r n : ℕ} {F : Observable}

structure Test (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (F : Observable) : Prop where
  scalar : IsScalarProbe F
  support : DependsOn F (box (r/2) : Set Site)
  center : (∫ σ, F σ ∂ν.toMeasure) = 0

def reference (ν : ProbabilityMeasure (SpinConfiguration 2)) : Observable := Unit.U ν 0

def site (n : ℕ) : Site := Pi.single 1 ((20*n : ℕ) : ℤ)

def meter (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (F : Observable) : ℝ :=
  (∫ σ, F σ * Unit.U ν (site n) σ ∂ν.toMeasure) / Unit.p ν (20*n)^2

theorem reference_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    IsBoundedObservable (reference ν) :=
  .of_continuous (Unit.U ν 0).continuous

theorem reference_support (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : 0 < r) : DependsOn (reference ν) (box r : Set Site) := by
  refine (Bond.edge_depends ν 0).mono (coe_subset.mpr ?_)
  have h0 : (0 : Site) ∈ box (r-1) := Stress.Fixed.Construction.WallGate.origin_mem _
  have hp := (Pressure.step_mem_box_succ h0 0).1
  rw [Nat.sub_add_cancel hr] at hp
  exact insert_subset (Stress.Fixed.Construction.WallGate.origin_mem _) (singleton_subset_iff.mpr hp)

theorem reference_test (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : 2 ≤ r) : Test ν r (reference ν) := by
  have hs := reference_support ν (by omega : 0 < r/2)
  refine ⟨⟨reference_bounded _,⟨_,hs⟩,fun O σ τ he => ?_⟩,hs,?_⟩
  · simp only [reference,Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,bondValue_apply,he,O.inner_map_map]
  · have hi := (bondValue 2 (0,0)).continuous.integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)
    simp only [reference,Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,readings]
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem meter_reference (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    meter ν n (reference ν) = 1 := by
  rw [meter,Unit.p_sq hν,Unit.heatCov_eq]
  exact div_self ((Unit.heatCov_pos hν (20*n)).ne' ∘ (Unit.heatCov_eq ν (20*n)).trans)

def remove (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ) (F : Observable) :
    Observable := F - a • reference ν

theorem Test.remove (h : Test ν r F) (hr : 2 ≤ r) (a : ℝ) :
    Test ν r (Scalar.remove ν a F) := by
  have hu := reference_test ν hr
  refine ⟨?_,?_,?_⟩
  · simpa only [Scalar.remove,one_smul,neg_smul,sub_eq_add_neg] using
      h.scalar.combination hu.scalar 1 (-a)
  · exact fun _ _ he => congrArg₂ (· - ·) (h.support he) (congrArg (a * ·) (hu.support he))
  · simp only [Scalar.remove,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [integral_sub (h.scalar.bounded.integrable ν)
      ((hu.scalar.bounded.integrable ν).const_mul a),integral_const_mul,
      h.center,hu.center,mul_zero,sub_zero]

theorem meter_remove (hν : IsFreeBoundaryState betaChi ν)
    (h : IsBoundedObservable F) (a : ℝ) (n : ℕ) :
    meter ν n (remove ν a F) = meter ν n F - a := by
  have hb : IsBoundedObservable (Unit.U ν (site n)) :=
    .of_continuous (Unit.U ν (site n)).continuous
  have hu := reference_bounded ν
  simp only [meter,remove,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc a]
  rw [integral_sub ((h.mul hb).integrable ν) (((hu.mul hb).integrable ν).const_mul a),
    integral_const_mul,sub_div,mul_div_assoc]
  rw [show (∫ σ, reference ν σ * Unit.U ν (site n) σ ∂ν.toMeasure) /
    Unit.p ν (20*n)^2 = 1 from meter_reference hν n,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
end
