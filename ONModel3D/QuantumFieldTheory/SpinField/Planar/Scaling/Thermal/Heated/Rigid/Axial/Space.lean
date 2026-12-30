module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Level

/-! Algebra of local readings and their higher moment bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Truncate (Strong high high_nonneg)

variable {β N M : ℝ} {l f : Observable → ℝ} {S R p : ℕ}

theorem Reader.resize (hl : Reader β S l) (hr : R ≤ S) : Reader β R l :=
  ⟨hl.add,hl.smul,fun Λ h => hl.update Λ (h.trans (Cut.box_subset hr))⟩

theorem Reader.scale (hl : Reader β S l) (a : ℝ) : Reader β S (a • l) where
  add X Y hX hY := by simp only [Pi.smul_apply,smul_eq_mul,hl.add X Y hX hY,mul_add]
  smul b X hX := by
    simp only [Pi.smul_apply,smul_eq_mul,hl.smul b X hX]
    ring
  update Λ h X hX := by simp only [Pi.smul_apply,hl.update Λ h X hX]

theorem Reader.subtract (hl : Reader β S l) (hf : Reader β S f) : Reader β S (l-f) where
  add X Y hX hY := by
    simp only [Pi.sub_apply,hl.add X Y hX hY,hf.add X Y hX hY]
    ring
  smul b X hX := by simp only [Pi.sub_apply,hl.smul b X hX,hf.smul b X hX,mul_sub]
  update Λ h X hX := by simp only [Pi.sub_apply,hl.update Λ h X hX,hf.update Λ h X hX]

theorem Reader.plus (hl : Reader β S l) (hf : Reader β S f) : Reader β S (l+f) := by
  simpa using hl.subtract (hf.scale (-1))

namespace Truncate

theorem Strong.weaken (hl : Strong β p l R N) (h : N ≤ M) : Strong β p l R M :=
  fun X hX hd => (hl X hX hd).trans (mul_le_mul_of_nonneg_right h (high_nonneg ..))

theorem Strong.scale (hl : Strong β p l R N) (a : ℝ) : Strong β p (a • l) R (|a| * N) := by
  intro X hX hd
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl X hX hd) (abs_nonneg _)

theorem Strong.subtract (hl : Strong β p l R N) (hf : Strong β p f R M) :
    Strong β p (l-f) R (N+M) := by
  intro X hX hd
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hl _ hX hd) (hf _ hX hd))

theorem Strong.plus (hl : Strong β p l R N) (hf : Strong β p f R M) :
    Strong β p (l+f) R (N+M) := by
  intro X hX hd
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hl _ hX hd) (hf _ hX hd))

end Truncate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
