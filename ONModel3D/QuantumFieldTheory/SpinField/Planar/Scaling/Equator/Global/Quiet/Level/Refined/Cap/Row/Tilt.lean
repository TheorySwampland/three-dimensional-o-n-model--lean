module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Distance
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith

/-! A centered self-adjoint contraction is the density change
of a normalized preparation of norm at most two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star)
open Cap.Local (response response_square)
open Refined.Blend (Affine)
open Read.Align (Close)
open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Y : H →L[ℂ] H} {b : ℝ} {F : H → ℝ}

theorem positive_one (hs : star Y = Y) (hn : ‖Y‖ ≤ 1) : 0 ≤ 1 + Y := by
  have h := Quarter.shifted Y hn
  have he : Read.Align.part Y = Y := by
    rw [Read.Align.part,hs,← two_smul ℂ Y,smul_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,
      inv_mul_cancel₀ two_ne_zero,one_smul]
  rwa [he] at h

omit [CompleteSpace H] in
theorem unit_expect (hΩ : ‖Ω‖ = 1) : expect Ω 1 = 1 := by
  rw [expect_apply,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hΩ]
  simp

theorem vacuum (h : Affine M Ω F) : response F Ω Ω = F Ω := by
  simpa using response_square h (one_mem M.commutant)

theorem tilt [Nontrivial H] (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1)
    (hy : Y ∈ M.commutant) (hs : star Y = Y) (hn : ‖Y‖ ≤ 1)
    (he : expect Ω Y = 0) (hb : Control M Ω Y b) :
    ∃ Z ∈ M.commutant, ‖Z‖ ≤ 2 ∧ ‖Z Ω‖ = 1 ∧ Close M Ω (Z Ω) b ∧
      F (Z Ω) - F Ω = response F Ω (Y Ω) := by
  let Z := CFC.sqrt (1+Y)
  have hz : star Z * Z = 1+Y := by
    rw [show Z = CFC.sqrt (1+Y) from rfl,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (positive_one hs hn)
  have hm : Z ∈ M.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => ?_
    have hh : Commute a (1+Y) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (add_mem (one_mem _) hy) _ ha
    exact (hh.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  have hd : ‖Z‖ ≤ 2 := by
    have hh := norm_add_le (1 : H →L[ℂ] H) Y
    rw [← hz,CStarRing.norm_star_mul_self,CStarRing.norm_one] at hh
    nlinarith only [hh,hn]
  have hu : ‖Z Ω‖ = 1 := by
    have ht := Blend.square Z Ω
    rw [hz,map_add,unit_expect hΩ,he,add_zero] at ht
    have hh := congrArg Complex.re ht
    rw [Complex.one_re,Complex.ofReal_re] at hh
    nlinarith only [hh,norm_nonneg (Z Ω)]
  refine ⟨Z,hm,hd,hu,?_,?_⟩
  · intro A ha hA
    rw [Blend.acted hm ha,hz,add_mul,one_mul,map_add,sub_add_cancel_left,norm_neg]
    exact hb A ha hA
  rw [← response_square h hm,hz,add_apply,one_apply_eq_self,add h (origin M Ω) ⟨_,hy,rfl⟩,
    vacuum h,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
