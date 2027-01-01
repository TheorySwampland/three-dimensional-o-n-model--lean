module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Test only preparations in the smaller commutant, with the
quarter norm still computed in the original physical algebra. -/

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

structure Estimate (A : VonNeumannAlgebra H) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (U : Motion H) (F : H → ℝ) (C : ℝ) : Prop where
  inclusion : B ≤ A
  vacuum : ‖Ω‖ = 1
  fixed : U Ω = Ω
  motion : conjugate U B = B
  affine : Affine A Ω F
  positive : 0 ≤ C
  bound : ∀ Y ∈ A.commutant, ‖Y Ω‖ = 1 → |F (Y Ω)| ≤ C * ‖Gap.average u v U Y‖

def includeSelf (h : B ≤ A) : self A.commutant →ₗ[ℝ] self B.commutant where
  toFun X := ⟨X.val,anti h X.property.1,X.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vector (h : B ≤ A) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (U : Motion H) :
    self A.commutant →ₗ[ℝ] H :=
  ((Scalar.center Ω U).restrictScalars ℝ).toLinearMap.comp ((Row.opposite u v).comp (includeSelf h))

def square (hy : Y ∈ A.commutant) : self A.commutant :=
  ⟨star Y * Y,mul_mem (star_mem hy) hy,by simp⟩

theorem Estimate.center (h : Estimate A u v U F C) (hy : Y ∈ A.commutant) (hx : ‖Y Ω‖ = 1) :
    vector h.inclusion u v U (square hy) = Gap.average u v U Y :=
  Scalar.centered u v h.motion h.fixed (anti h.inclusion hy) hx

theorem Estimate.one (h : Estimate A u v U F C) :
    vector h.inclusion u v U ⟨1,one_mem _,star_one _⟩ = 0 := by
  change Scalar.center Ω U (Quarter.test v
    (by rwa [VonNeumannAlgebra.commutant_commutant]) 1 (π/2)) = 0
  rw [Scalar.test_one,Scalar.center_apply,h.fixed,inner_self_eq_norm_sq_to_K,h.vacuum]
  simp [← two_smul ℂ Ω,smul_smul]

theorem Estimate.zero (h : Estimate A u v U F C) : F Ω = 0 := by
  have he := h.bound 1 (one_mem _) h.vacuum
  have hs : square (one_mem A.commutant) = ⟨1,one_mem _,star_one _⟩ :=
    Subtype.ext (by simp [square])
  rwa [← h.center (one_mem _) h.vacuum,hs,h.one,norm_zero,mul_zero,abs_nonpos_iff] at he

theorem Estimate.unit (h : Estimate A u v U F C) (hy : Y ∈ A.commutant) :
    |F (Y Ω)| ≤ C * ‖vector h.inclusion u v U (square hy)‖ := by
  by_cases hz : Y Ω = 0
  · rw [hz,h.affine.zero,abs_zero]
    exact mul_nonneg h.positive (norm_nonneg _)
  let r := ‖Y Ω‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hm : (r:ℂ) • Y ∈ A.commutant := A.commutant.toStarSubalgebra.smul_mem hy _
  have hx : ‖((r:ℂ) • Y) Ω‖ = 1 := by
    rw [_root_.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have he : square hm = r^2 • square hy := by
    apply Subtype.ext
    change star ((r:ℂ) • Y) * ((r:ℂ) • Y) = (r^2:ℝ) • (star Y * Y)
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
      smul_smul,← sq,← Complex.ofReal_pow,Complex.coe_smul]
  have hh := h.bound _ hm hx
  rw [← h.center hm hx,he,map_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),_root_.smul_apply,
    h.affine.scale ⟨_,hy,rfl⟩ _ hr,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm C] at hh
  exact le_of_mul_le_mul_left hh (sq_pos_of_pos hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image
end
