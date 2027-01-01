module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Estimate
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! A positive translate of a self-adjoint contraction gives the
linear row bound. The translated vacuum term vanishes on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self line)
open Cap.Local (response)
open Refined.Blend (Affine Prepared)
open scoped Real InnerProductSpace ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {U : Motion H} {F : H → ℝ}
    {Y : H →L[ℂ] H} {C : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem Estimate.contraction (h : Estimate A u v U F C) (X : self A.commutant)
    (hn : ‖X‖ ≤ 1) : |line h.affine X| ≤ C * ‖vector h.inclusion u v U X‖ := by
  let Y := CFC.sqrt (1+X.val)
  have hy : Y ∈ A.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => ?_
    have hh : Commute a (1+X.val) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (add_mem (one_mem _) X.property.1) _ ha
    exact (hh.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  let I : self A.commutant := ⟨1,one_mem _,star_one _⟩
  have he : square hy = I + X := by
    apply Subtype.ext
    change star (CFC.sqrt (1+X.val)) * CFC.sqrt (1+X.val) = 1+X.val
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (Row.positive_one X.property.2 hn)
  have ht : line h.affine I = 0 := (Row.vacuum h.affine).trans h.zero
  have hv : vector h.inclusion u v U I = 0 := h.one
  have hh := h.unit hy
  rw [← Local.response_square h.affine hy] at hh
  change |line h.affine (square hy)| ≤ _ at hh
  rwa [he,map_add,map_add,ht,hv,zero_add,zero_add] at hh

theorem Estimate.line_bound (h : Estimate A u v U F C) (X : self A.commutant) :
    |line h.affine X| ≤ C * ‖vector h.inclusion u v U X‖ := by
  by_cases hz : X = 0
  · simp [hz]
  have hx := norm_pos_iff.mpr hz
  have hn : ‖‖X‖⁻¹ • X‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  have ht := h.contraction _ hn
  rw [map_smul,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    abs_mul,abs_of_pos (inv_pos.mpr hx),mul_left_comm C] at ht
  exact le_of_mul_le_mul_left ht (inv_pos.mpr hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image
end
