module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Gram
import Mathlib.Analysis.Complex.Isometry

/-! A charge-zero cosine tensor is fixed by every spin frame.
In circle coordinates the reflected case contributes the conjugate
of the original tensor, which has the same real part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

open StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral.Fourier (charge multiply cosine)

private def parity (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private theorem reflect_single (i : Fin 2) :
    conj (XY.complexCoord (EuclideanSpace.single i 1)) =
      XY.complexCoord (parity i • EuclideanSpace.single i 1) := by
  apply XY.complexCoord.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  have eq (z : ℂ) : (XY.complexCoord.symm z).ofLp = ![z.re,z.im] :=
    Complex.orthonormalBasisOneI_repr_apply z
  have hh := (eq (XY.complexCoord (EuclideanSpace.single i 1))).symm
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  ext j
  have h₀ := congrFun hh 0
  have h₁ := congrFun hh 1
  change (XY.complexCoord.symm _).ofLp j = _
  rw [eq,Complex.conj_re,Complex.conj_im]
  change (XY.complexCoord _).re = _ at h₀
  change (XY.complexCoord _).im = _ at h₁
  rw [h₀,h₁]
  change ![EuclideanSpace.single i (1:ℝ) 0,-EuclideanSpace.single i (1:ℝ) 1] j =
    (parity i • EuclideanSpace.single i (1:ℝ)) j
  erw [PiLp.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [parity]

private theorem parity_product {n : ℕ} (q : Fin n → Bool) (i : Spin.Color n) :
    (∏ k, parity (i k)) * (product q i).re = (product q i).re := by
  have h : ((∏ k, parity (i k) : ℝ) : ℂ) * product q i = product (fun k => !(q k)) i := by
    rw [Complex.ofReal_prod,Thermal.Dose.Neutral.Fourier.product,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases hq : q k <;> by_cases hi : i k = 0 <;> simp [parity,leg,hq,hi]
  rw [reverse_product] at h
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re] using congrArg Complex.re h

theorem invariant {n : ℕ} {q : Fin n → Bool} (hq : charge q = 0) :
    Spin.Invariant (fun i => (product q i).re) := by
  intro U i
  obtain ⟨z,hz⟩ := linear_isometry_complex (XY.complexCoord.symm.trans
    (U.trans XY.complexCoord))
  have h := multiply q i z
  rw [hq,zpow_zero,Circle.coe_one,one_mul] at h
  have hr : (product q i).re = ∑ j, Spin.coefficient (XY.spinMul z) i j * (product q j).re := by
    simpa [Complex.mul_re] using congrArg Complex.re h.symm
  have hu (v : SpinSpace 2) : XY.complexCoord.symm.trans (U.trans XY.complexCoord)
      (XY.complexCoord v) = XY.complexCoord (U v) := by
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  rcases hz with hz | hz
  · have he : U = XY.spinMul z := by
      ext v : 1
      apply XY.complexCoord.injective
      rw [← hu v,hz]
      exact (XY.complexCoord.apply_symm_apply (XY.phaseMul z (XY.complexCoord v))).symm
    rw [he]
    exact hr
  have he (j : Fin 2) :
      U (EuclideanSpace.single j 1) = parity j • XY.spinMul z (EuclideanSpace.single j 1) := by
    apply XY.complexCoord.injective
    rw [← hu,hz,LinearIsometryEquiv.trans_apply,Complex.conjLIE_apply,reflect_single,
      ← map_smul (XY.spinMul z)]
    exact (XY.complexCoord.apply_symm_apply (XY.phaseMul z (XY.complexCoord _))).symm
  have hc (j : Spin.Color n) : Spin.coefficient U i j =
      (∏ k, parity (i k)) * Spin.coefficient (XY.spinMul z) i j := by
    rw [Spin.coefficient,Spin.coefficient,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [he]
    rfl
  simp only [hc,mul_assoc,← Finset.mul_sum,← hr,parity_product]

theorem cosine_mem (K : Kernel 2) (Δ : ℝ) (a : Sheet) (ha : charge a.q = 0) :
    cosine K Δ a.z a.q ∈ Thermal.Dose.Leg.Insert.neutral K Δ := by
  let t : Spin.Test := ⟨a.word (fun _ => 0),_,invariant ha⟩
  have h : cosine K Δ a.z a.q = Thermal.Dose.Leg.Insert.contracted K Δ t := by
    rw [cosine,Thermal.Dose.Leg.Insert.contracted]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vector_eq_state]
    rfl
  rw [h]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t,rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
