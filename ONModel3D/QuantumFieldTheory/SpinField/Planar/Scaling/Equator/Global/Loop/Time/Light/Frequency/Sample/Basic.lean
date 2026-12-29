module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Signed
import Mathlib.Tactic.Ring

/-! # Polynomial cancellation in the signed sample -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

/-- The probe weights applied to the forward and backward time samples. -/
def signed (odd : Bool) (m : ℕ) (f : ℤ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j * (f j - phase odd * f (-(j : ℤ)))

private def signedLinear (odd : Bool) (m : ℕ) : (ℤ → ℂ) →ₗ[ℂ] ℂ where
  toFun := signed odd m
  map_add' f g := by
    simp only [signed, Pi.add_apply, mul_add, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, signed, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem signed_monomial (odd : Bool) (m : ℕ) {k : ℕ} (hk : k ≤ 100*m) :
    signed odd m (fun j => (j : ℂ)^k) = 0 := by
  calc
    _ = (∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j * (j : ℂ)^k) -
        phase odd * (∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j * (-(j : ℂ))^k) := by
      simp only [signed, Int.cast_natCast, Int.cast_neg, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = 0 := sub_eq_zero.mpr (test_cancel odd m hk)

theorem signed_polynomial (odd : Bool) (m : ℕ) (P : Polynomial ℂ)
    (hP : P.natDegree ≤ 100*m) (c : ℂ) :
    signed odd m (fun j => P.eval (c*(j : ℂ))) = 0 := by
  have hf : (fun j : ℤ => P.eval (c*(j : ℂ))) =
      ∑ k ∈ Finset.range (100*m+1), (P.coeff k * c^k) • (fun j : ℤ => (j : ℂ)^k) := by
    funext j
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
  change signedLinear odd m (fun j => P.eval (c*(j : ℂ))) = 0
  rw [hf, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [map_smul]
  have hm : signedLinear odd m (fun j => (j : ℂ)^k) = 0 :=
    signed_monomial odd m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hm, smul_zero]

/-- A uniform polynomial approximation bounds the signed sample by the coefficient sum. -/
theorem signed_bound (odd : Bool) (m : ℕ) (f : ℤ → ℂ) (P : Polynomial ℂ)
    (hP : P.natDegree ≤ 100*m) (c : ℂ) {ε : ℝ}
    (hε : ∀ j : ℤ, j.natAbs ≤ 100*m → ‖f j - P.eval (c*(j : ℂ))‖ ≤ ε) :
    ‖signed odd m f‖ ≤ 8*(mass+1)*Real.exp (309*m)*ε := by
  let e : ℤ → ℂ := f - (fun j : ℤ => P.eval (c*(j : ℂ)))
  have he : signed odd m e = signed odd m f := by
    change signedLinear odd m (f - (fun j : ℤ => P.eval (c*(j : ℂ)))) = signedLinear odd m f
    have h := signed_polynomial odd m P hP c
    change signedLinear odd m (fun j => P.eval (c*(j : ℂ))) = 0 at h
    rw [map_sub, h, sub_zero]
  have hε' (j : ℤ) (hj : j.natAbs ≤ 100*m) : ‖e j‖ ≤ ε := hε j hj
  have hε₀ : 0 ≤ ε := (norm_nonneg (e 0)).trans (hε' 0 (Nat.zero_le _))
  rw [← he]
  calc
    ‖signed odd m e‖ ≤ ∑ j ∈ Finset.range (100*m+1), ‖(test odd m).coeff j‖ * (2*ε) := by
      unfold signed
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj' : j ≤ 100*m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_phase, one_mul, two_mul]
      exact add_le_add
        (hε' (j : ℤ) (by simpa only [Int.natAbs_natCast] using hj'))
        (hε' (-(j : ℤ)) (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hj'))
    _ = (∑ j ∈ Finset.range (100*m+1), ‖(test odd m).coeff j‖) * (2*ε) := by rw [Finset.sum_mul]
    _ ≤ (4*(mass+1)*Real.exp (309*m)) * (2*ε) :=
      mul_le_mul_of_nonneg_right (test_coeff odd m) (mul_nonneg (by norm_num) hε₀)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
