module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Partition
import Mathlib.Tactic.Ring

/-! The actual annular comparison frame is valid at every positive
magnification, with no changes of boundary convention. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Price (Shape)

variable {A B T : Set ℂ} {R r d L : ℝ} {b : Prop}

theorem placed (g : Shape R r d b A B T) (hL : 0 < L) :
    Shape (L*R) (L*r) d b (magnify L A) (magnify L B) (magnify L T) := by
  refine ⟨mul_pos hL g.positive,mul_le_mul_of_nonneg_left g.inner hL.le,
    (mul_le_mul_of_nonneg_left g.outer hL.le).trans_eq (by ring),g.width,
    g.first.magnify hL,g.base.magnify hL,g.last.magnify hL,Curve.scaled_disjoint hL g.left,
    Curve.scaled_disjoint hL g.right,?_,?_,?_,?_⟩
  · intro z hz
    rw [magnify,magnify,← image_union] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [norm_smul,Real.norm_of_nonneg hL.le]
    exact (mul_le_mul_of_nonneg_left (g.extent _ hx) hL.le).trans_eq (by ring)
  · rintro _ ⟨x,hx,rfl⟩
    rw [Complex.smul_re,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g.start _ hx) hL.le
  · rintro _ ⟨x,hx,rfl⟩
    rw [Complex.smul_re,smul_eq_mul,mul_left_comm d L,← mul_neg]
    exact mul_le_mul_of_nonneg_left (g.finish _ hx) hL.le
  intro z
  obtain ⟨x,rfl⟩ : ∃ x : ℂ, L • x = z := ⟨L⁻¹ • z,smul_inv_smul₀ hL.ne' _⟩
  rw [Complex.smul_re,smul_eq_mul,abs_mul,abs_of_pos hL,mul_left_comm d L,
    mul_lt_mul_iff_right₀ hL]
  intro hx
  have hB : L • x ∈ magnify L B ↔ x ∈ B :=
    (smul_right_injective ℂ hL.ne').mem_set_image
  rw [hB,g.section_mem x hx,norm_smul,Real.norm_of_nonneg hL.le,Complex.smul_im,
    smul_eq_mul,mul_left_comm (2:ℝ) L,← mul_add,mul_lt_mul_iff_right₀ hL,
    mul_lt_mul_iff_right₀ hL,mul_pos_iff_of_pos_left hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
