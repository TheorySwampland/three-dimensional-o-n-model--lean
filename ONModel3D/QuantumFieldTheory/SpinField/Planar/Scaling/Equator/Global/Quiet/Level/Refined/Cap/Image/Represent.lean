module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Project
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A limiting self-adjoint physical row recovers the values of
the one-sided form on all sector-preserving preparations. -/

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

open Filter Set
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_star expect_star_mul)
open scoped Topology

structure Represents (A : VonNeumannAlgebra H) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (F : H → ℝ) (w : H) (Z : ℕ → self B) : Prop where
  inclusion : B ≤ A
  affine : Affine A Ω F
  converges : Tendsto (fun j => Row.quarter u v (Z j)) atTop (𝓝 w)
  reads : ∀ Y ∈ A.commutant, star Y = Y →
    ⟪w,Quarter.test v (by rwa [VonNeumannAlgebra.commutant_commutant]) Y (π/2)⟫_ℂ =
      (response F Ω (Y Ω) : ℂ)

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem real (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) {w : H} {Z : ℕ → self B}
    (ht : Tendsto (fun j => Row.quarter u v (Z j)) atTop (𝓝 w)) (X : self B.commutant) :
    ⟪w,Row.opposite u v X⟫_ℂ = (⟪w,Row.opposite u v X⟫_ℝ : ℂ) := by
  have he (j : ℕ) : ⟪Row.quarter u v (Z j),Row.opposite u v X⟫_ℂ =
      (⟪Row.quarter u v (Z j),Row.opposite u v X⟫_ℝ : ℂ) := by
    rw [real_inner_eq_re_inner ℂ]
    have hh : ⟪Row.quarter u v (Z j),Row.opposite u v X⟫_ℂ = expect Ω ((Z j).val * X.val) := by
      refine (Gap.opposite u v (by rwa [VonNeumannAlgebra.commutant_commutant])
        (Z j).property.1 X.property.1).trans ?_
      rw [(Z j).property.2,X.property.2,← expect_star_mul,(Z j).property.2]
    rw [hh]
    have h := expect_star Ω ((Z j).val * X.val)
    rw [star_mul,X.property.2,(Z j).property.2,← VonNeumannAlgebra.mem_commutant_iff.mp
      X.property.1 _ (Z j).property.1,Complex.star_def] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  exact tendsto_nhds_unique_of_eventuallyEq
    (ht.inner (𝕜 := ℂ) tendsto_const_nhds)
    ((ht.inner (𝕜 := ℝ) tendsto_const_nhds).ofReal) (.of_forall he)

theorem Estimate.represent (h : Estimate A u v U F C) :
    ∃ w Z, Represents A u v F w Z := by
  obtain ⟨z,_,he⟩ := Row.extension (vector h.inclusion u v U)
    (line h.affine) h.positive h.line_bound
  obtain ⟨w,Z,ht,hz⟩ := project u v ((Scalar.center Ω U).adjoint z)
  refine ⟨w,Z,h.inclusion,h.affine,ht,fun Y hy hs => ?_⟩
  let X : self A.commutant := ⟨Y,hy,hs⟩
  let W := includeSelf h.inclusion X
  change ⟪w,Row.opposite u v W⟫_ℂ = (line h.affine X : ℂ)
  rw [real u v ht W,← hz W,he X,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem Represents.value {w : H} {Z : ℕ → self B} (h : Represents A u v F w Z)
    (hy : Y ∈ A.commutant) : ⟪w,Gap.start u v Y⟫_ℂ = (F (Y Ω) : ℂ) := by
  rw [← Local.response_square h.affine hy]
  exact h.reads _ (mul_mem (star_mem hy) hy) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image
end
