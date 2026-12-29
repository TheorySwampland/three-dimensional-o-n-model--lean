module

public import UniqueCFT.Conformal.Tube.Boundary
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Interior time derivatives along a forward ray. Compact support
of the test allows the real gradient identity to pass under the
integral without a bound on the kernel at spatial infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Interior

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open MeasureTheory Filter Complex Set
open UniqueCFT.Tube (isOpen_tube)
open scoped Topology

variable {n : ℕ} {y : Config 2 n} {t : ℝ} {F : ComplexConfig 2 n → ℂ}

def lift (n : ℕ) : Config 2 n →L[ℝ] ComplexConfig 2 n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2))

theorem approach_eq (x y : Config 2 n) (t : ℝ) :
    approach x y t = lift n x + t • (I • lift n y) := by
  funext i j
  change (x i j : ℂ) + (t:ℂ) * (y i j : ℂ) * I =
    (x i j : ℂ) + t • (I * (y i j : ℂ))
  rw [real_smul]
  ring

theorem smooth (hf : DifferentiableOn ℂ F (forwardTube 2 n)) (hy : ForwardDirection y)
    (ht : 0 < t) (x : Config 2 n) : ContDiffAt ℝ 1 F (approach x y t) := by
  have h := analyticAt_of_differentiableOn_product (isOpen_tube n) hf
    (IsingI.approach_mem_forwardTube hy ht x)
  exact h.contDiffAt.restrict_scalars ℝ

theorem slice (hf : DifferentiableOn ℂ F (forwardTube 2 n)) (hy : ForwardDirection y)
    (ht : 0 < t) : ContDiff ℝ 1 (fun x => F (approach x y t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hh : ContDiff ℝ 1 (fun z => approach z y t) := by
    simp_rw [approach_eq]
    fun_prop
  exact (smooth hf hy ht x).comp x hh.contDiffAt

theorem derivative (hf : DifferentiableOn ℂ F (forwardTube 2 n)) (hy : ForwardDirection y)
    (ht : 0 < t) (x : Config 2 n) :
    HasDerivAt (fun v : ℝ => F (approach x y v))
      (I * fderiv ℝ (fun u => F (approach u y t)) x y) t := by
  have hx : HasFDerivAt (fun u => approach u y t) (lift n) x := by
    simp_rw [approach_eq]
    exact (lift n).hasFDerivAt.add_const _
  have ht' : HasDerivAt (fun v : ℝ => approach x y v) (I • lift n y) t := by
    simp_rw [approach_eq]
    simpa using ((hasDerivAt_id' t).smul_const (I • lift n y)).const_add (lift n x)
  have hd := (hf.differentiableAt
    ((isOpen_tube n).mem_nhds (IsingI.approach_mem_forwardTube hy ht x))).hasFDerivAt
  have he : HasFDerivAt (fun u => F (approach u y t))
      (((fderiv ℂ F (approach x y t)).restrictScalars ℝ).comp (lift n)) x :=
    (hd.restrictScalars ℝ).comp x hx
  rw [he.fderiv,ContinuousLinearMap.comp_apply]
  have h := (hd.restrictScalars ℝ).comp_hasDerivAt t ht'
  change HasDerivAt (fun v : ℝ => F (approach x y v))
    (fderiv ℂ F (approach x y t) (I • lift n y)) t at h
  rw [map_smul,smul_eq_mul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Interior
end
