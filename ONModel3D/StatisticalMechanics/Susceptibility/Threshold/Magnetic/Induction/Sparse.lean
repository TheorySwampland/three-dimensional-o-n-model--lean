module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Sparse

/-! Both parities are preserved when the observation is cut at a fixed
height and averaged over a symmetric sparse array. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open MeasureTheory QuantumFieldTheory.SpinField.Planar
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Displacement.Odd (tail sparse sparse_apply width cell)
open Scaling.Thermal
open QFTInfra.LatticeMaximalCorrelation renaming shift → moved
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r : ℕ}

theorem Test.sub (hX : Test r X) (hY : Test r Y) : Test r (X-Y) := by
  refine ⟨hX.base.sub hY.base,fun σ τ h => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,hX.spin σ τ h,hY.spin σ τ h,neg_sub_neg,neg_sub]

theorem Test.smul (hX : Test r X) (a : ℝ) : Test r (a • X) := by
  refine ⟨⟨hX.base.bounded.smul _,fun _ _ h => congrArg (a * ·) (hX.base.support h),
    fun O hO σ τ h => congrArg (a * ·) (hX.base.invariant O hO σ τ h),
    fun σ => ?_⟩,fun σ τ h => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,hX.base.odd,mul_neg]
  · simp only [Pi.smul_apply,smul_eq_mul,hX.spin σ τ h,mul_neg]

theorem Test.high (hX : Test r X) (L : ℝ) : Test r (tail L X) := by
  refine ⟨hX.base.high L,fun σ τ h => ?_⟩
  simp only [tail,hX.spin σ τ h,abs_neg]
  split <;> simp

theorem Test.sparse (hX : Test r X) (hν : Detect.Row β ν) (d : ℕ) :
    Test (width d * r) (sparse d r X) := by
  refine ⟨Detect.Displacement.Odd.Test.sparse hX.base hν d,fun σ τ h => ?_⟩
  have hs (u : Site) : moved (cell r u) X τ = -moved (cell r u) X σ :=
    hX.spin (moveSpin (cell r u) σ) (moveSpin (cell r u) τ) fun x => h (cell r u + x)
  simp only [sparse_apply,hs,Finset.sum_neg_distrib,mul_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
