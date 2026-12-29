module

public import Mathlib.Algebra.Module.LinearMap.End

/-! A difference in the kernel of an observation stays in the
kernel under its iterates. A fixed increment therefore gives an
arithmetic progression in the observed coordinates. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark

open Module

variable {R E F : Type*} [CommSemiring R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]

theorem affine_orbit (P : Module.End R E) (δ : E →ₗ[R] F)
    (hker : ∀ x, δ x = 0 → δ (P x) = 0) {y z : E}
    (hz : P z = z) (hy : δ (P y-y) = δ z) (n : ℕ) :
    δ ((P^n) y) = δ y + n • δ z := by
  have hkp (x : E) (hx : δ x = 0) (k : ℕ) : δ ((P^k) x) = 0 := by
    induction k with
    | zero => simpa only [pow_zero,one_apply_eq_self] using hx
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact hker _ ih
  have hzp (k : ℕ) : (P^k) z = z := by
    induction k with
    | zero => simp only [pow_zero,one_apply_eq_self]
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,hz]
  have hstep (k : ℕ) : δ ((P^(k+1)) y) - δ ((P^k) y) = δ z := by
    have hsub : δ (P y-y-z) = 0 := by rw [map_sub,hy,sub_self]
    have h := hkp (P y-y-z) hsub k
    rw [map_sub,map_sub,hzp,map_sub,map_sub,sub_eq_zero] at h
    simpa only [pow_succ,mul_apply_eq_comp] using h
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self,zero_nsmul,add_zero]
  | succ n ih =>
    calc
      _ = δ z + δ ((P^n) y) := sub_eq_iff_eq_add.mp (hstep n)
      _ = _ := by rw [ih,succ_nsmul]; ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark
end
