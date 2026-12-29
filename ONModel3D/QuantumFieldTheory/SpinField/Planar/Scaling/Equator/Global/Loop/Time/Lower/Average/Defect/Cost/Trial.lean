module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Trial

/-! Lengthening the ordinary heat on both ends of a filtered trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Light.Slab.Cancellation (offsets mem_offsets)
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem trial_extend (K X Y : Matrix I I ℂ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    {m L L' : ℕ} (hL : 100*m < L) (hL' : L ≤ L') :
    trial K X Y p m L' = K^(2*(L'-L))*trial K X Y p m L*K^(2*(L'-L)) := by
  simp only [trial,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL := (mem_offsets.mp hj).trans_lt hL
  congr 1
  by_cases h : 0 ≤ j
  · simp only [h,ite_true]
    rw [show 2*(L'-j.natAbs) = 2*(L'-L)+2*(L-j.natAbs) by omega,
      show 2*L' = 2*L+2*(L'-L) by omega, pow_add, pow_add]
    simp only [mul_assoc]
  · simp only [h,ite_false]
    rw [show 2*(L'-j.natAbs) = 2*(L-j.natAbs)+2*(L'-L) by omega,
      show 2*L' = 2*(L'-L)+2*L by omega, pow_add, pow_add]
    simp only [mul_assoc]

theorem trial_mono (K X Y : Matrix I I ℂ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    {m L L' : ℕ} (hL : 100*m < L) (hL' : L ≤ L') {a : ℝ}
    (h : ‖trial K X Y p m L‖ ≤ ‖K‖^(4*L)*a) :
    ‖trial K X Y p m L'‖ ≤ ‖K‖^(4*L')*a := by
  rcases isEmpty_or_nonempty I with hI | hI
  · let _ := hI
    have hK : K = 0 := Subsingleton.elim _ _
    have htrial : trial K X Y p m L' = 0 := Subsingleton.elim _ _
    have hpos : 4*L' ≠ 0 := by omega
    rw [htrial,hK,norm_zero,zero_pow hpos,zero_mul]
  · let _ := hI
    let d := 2*(L'-L)
    rw [trial_extend K X Y p hL hL']
    change ‖K^d*trial K X Y p m L*K^d‖ ≤ _
    calc
      _ ≤ ‖K^d*trial K X Y p m L‖*‖K^d‖ := norm_mul_le ..
      _ ≤ ‖K^d‖*‖trial K X Y p m L‖*‖K^d‖ := by
        gcongr
        exact norm_mul_le ..
      _ ≤ ‖K‖^d*(‖K‖^(4*L)*a)*‖K‖^d := by
        have h₁ := mul_le_mul (norm_pow_le K d) h (norm_nonneg _) (by positivity)
        have h₂ : 0 ≤ ‖K‖^d*(‖K‖^(4*L)*a) :=
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h₁
        exact mul_le_mul h₁ (norm_pow_le K d) (norm_nonneg _) h₂
      _ = _ := by
        rw [show 4*L' = d+4*L+d by dsimp [d]; omega, pow_add, pow_add]
        ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
