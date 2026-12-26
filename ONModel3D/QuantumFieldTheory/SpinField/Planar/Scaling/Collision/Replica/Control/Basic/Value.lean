module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Definition

/-! The weights are multiplicative in the four sets of endpoints.
Restoring a removed occurrence uses multiplication only, even at a
site with zero weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Units

open NonGaussian.Bridge

variable {I : Type} (R : Units I)

theorem rate_nonneg {v : I → ℝ} (hv : 0 ≤ v) (i : I) : 0 ≤ R.rate v i :=
  mul_nonneg (mul_nonneg (hv i) (R.ha i)) (R.hb i)

theorem rate_swap (v : I → ℝ) (i : I) : R.swap.rate v i = R.rate v i :=
  mul_right_comm _ _ _

variable [Fintype I] (p n s t : I → ℕ)

theorem value_nonneg : 0 ≤ R.value p n s t :=
  mul_nonneg (mul_nonneg (mul_nonneg (Weight.prod_nonneg R.ha p) (Weight.prod_nonneg R.hb n))
    (Weight.prod_nonneg R.hb s)) (Weight.prod_nonneg R.ha t)

theorem value_swap : R.swap.value n p t s = R.value p n s t := by
  simp only [value, swap]
  ac_rfl

theorem value_exchange : R.swap.value s t p n = R.value p n s t := by
  simp only [value, swap]
  ac_rfl

variable [DecidableEq I]

theorem value_add_p (i : I) :
    R.value (p + Pi.single i 1) n s t = R.value p n s t * R.a i := by
  rw [value, Weight.prod_add, Weight.prod_single, value]
  ac_rfl

theorem value_add_n (i : I) :
    R.value p (n + Pi.single i 1) s t = R.value p n s t * R.b i := by
  rw [value, Weight.prod_add, Weight.prod_single, value]
  ac_rfl

theorem value_add_s (i : I) :
    R.value p n (s + Pi.single i 1) t = R.value p n s t * R.b i := by
  rw [value, Weight.prod_add, Weight.prod_single, value]
  ac_rfl

theorem value_add_t (i : I) :
    R.value p n s (t + Pi.single i 1) = R.value p n s t * R.a i := by
  rw [value, Weight.prod_add, Weight.prod_single, value, ← mul_assoc]

theorem value_remove_p {i : I} (hi : p i ≠ 0) :
    R.value (p - Pi.single i 1) n s t * R.a i = R.value p n s t := by
  rw [← value_add_p, Sector.restore_single hi]

theorem value_remove_n {i : I} (hi : n i ≠ 0) :
    R.value p (n - Pi.single i 1) s t * R.b i = R.value p n s t := by
  rw [← value_add_n, Sector.restore_single hi]

theorem value_remove_s {i : I} (hi : s i ≠ 0) :
    R.value p n (s - Pi.single i 1) t * R.b i = R.value p n s t := by
  rw [← value_add_s, Sector.restore_single hi]

theorem value_remove_t {i : I} (hi : t i ≠ 0) :
    R.value p n s (t - Pi.single i 1) * R.a i = R.value p n s t := by
  rw [← value_add_t, Sector.restore_single hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Units
