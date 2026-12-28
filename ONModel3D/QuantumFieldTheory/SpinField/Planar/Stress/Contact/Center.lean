module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.BandBound

/-! The spatial weight before and after freezing. Its lattice mass and
second moment use the same finite support and the original tensor
test, uniformly along the chosen mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {b : Spacing} {a : ℕ → Spacing}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {M P R : ℝ}
    {Z Y : Finset Site} {q : Site → ℝ}

theorem CenterBound.of_sup (hP : 0 < P)
    (hm : ∑ x ∈ Z, b.val ^ 3 * |q x| ≤ P) (hu : ∀ x, |q x| ≤ P) :
    CenterBound b Z q P := by
  refine ⟨hP, hm, ?_⟩
  rw [sq P]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hP.le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← sq_abs, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)) (pow_nonneg b.property.le _)

theorem CenterBound.mul (hq : CenterBound b Z q P) (hM : 0 < M)
    {p : Site → ℝ} (hp : ∀ x, |p x| ≤ M) :
    CenterBound b Z (fun x => q x * p x) (P * M) := by
  refine ⟨mul_pos hq.pos hM, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hq.mass hM.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _)) (pow_nonneg b.property.le _)
  · rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq.square (sq_nonneg M))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [mul_pow, mul_assoc]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hp x) 2
    rw [sq_abs] at ht
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (pow_nonneg b.property.le _)

def centerWeight (b : Spacing) (A : Point 2 → Tensor) (t : Fin 3 × Fin 3) (x : Site) : ℝ :=
  A (position b x) t.1 t.2 / 2

theorem center_bound (ha : Vanishing a) (hA : IsWindow A) (t : Fin 3 × Fin 3) :
    ∃ P : ℝ, 0 < P ∧ ∀ k Z, CenterBound (a k) Z (centerWeight (a k) A t) P := by
  obtain ⟨P, hP, hp⟩ := tensor_mass_bound ha hA t
  have hc : HasCompactSupport (fun v => A v t.1 t.2 / 2) :=
    hA.1.comp_left (g := fun T : Tensor => T t.1 t.2 / 2) (by simp)
  obtain ⟨Q, hq⟩ := hc.exists_bound_of_continuous
    ((hA.continuous_entry t.1 t.2).div_const 2)
  have hpos := hP.trans_le (le_max_left P Q)
  refine ⟨max P Q, hpos, fun k Z => CenterBound.of_sup hpos
    ((hp k Z).trans (le_max_left _ _)) (fun x => ?_)⟩
  rw [centerWeight, ← Real.norm_eq_abs]
  exact (hq _).trans (le_max_right _ _)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
