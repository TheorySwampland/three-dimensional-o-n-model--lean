module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Gap
import Mathlib.Tactic.FieldSimp

/-! With unequal endpoint gaps, the surplus steps can be applied to the
endpoint vectors before using the common-gap comparison. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gap

open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem pow_apply_le {A : H →L[ℂ] H} (hn : ‖A‖ ≤ 1) (n : ℕ) (x : H) : ‖(A^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    change ‖A ((A^n) x)‖ ≤ ‖x‖
    exact ((A.le_of_opNorm_le hn _).trans_eq (one_mul _)).trans ih

private noncomputable def normalized (A : H →L[ℂ] H) (l k : ℕ) (C : ℝ) (x : H) : H :=
  (A^(l-k)) ((C:ℂ)⁻¹ • x)

private theorem normalized_bound {A : H →L[ℂ] H} (hn : ‖A‖ ≤ 1) (l k : ℕ) {C X : ℝ} (hC : 0 < C)
    {x : H} (hx : ‖x‖ ≤ X) : ‖normalized A l k C x‖ ≤ X/C := by
  refine (pow_apply_le hn (l-k) _).trans ?_
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hx hC.le

private theorem normalized_restore (A : H →L[ℂ] H) {l k : ℕ} (hkl : k ≤ l) {C : ℝ} (hC : 0 < C)
    (x : H) : (C:ℂ) • (A^k) (normalized A l k C x) = (A^l) x := by
  change (C:ℂ) • (A^k * A^(l-k)) ((C:ℂ)⁻¹ • x) = _
  rw [← pow_add,Nat.add_sub_of_le hkl,map_smul,smul_smul,mul_inv_cancel₀,one_smul]
  exact_mod_cast hC.ne'

theorem route [CompleteSpace H] {A L T : H →L[ℂ] H}
    (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) (hL : ‖L‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    {l u r w : ℕ} (hl : 0 < l) (hu : 0 < u) {x y : H} {C D X Y R : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y)
    (h : let k := min l u
         let x' := (A^(l-k)) ((C:ℂ)⁻¹ • x)
         let y' := (A^(u-k)) ((D:ℂ)⁻¹ • y)
         ‖coefficient A L T k r (k+r+w) x' y' - coefficient A T L (k+r+w) r k x' y'‖ ≤ R) :
    ‖coefficient A L T l r u x y - coefficient A T L l r u x y‖ ≤
      C*D*R + 2*X*Y*(((r+w:ℕ):ℝ)/min l u) := by
  let k := min l u
  let x' := normalized A l k C x
  let y' := normalized A u k D y
  have hk : 0 < k := lt_min hl hu
  have hxy := compare hA hn hL hT hk (normalized_bound hn l k hC hx) (normalized_bound hn u k hD hy) h
  have hleft : (C:ℂ) • (A^k) x' = (A^l) x := normalized_restore A (min_le_left l u) hC x
  have hright : (D:ℂ) • (A^k) y' = (A^u) y := normalized_restore A (min_le_right l u) hD y
  have he (L T : H →L[ℂ] H) :
      coefficient A L T l r u x y = (C:ℂ)*(D:ℂ)*coefficient A L T k r k x' y' := by
    unfold coefficient
    rw [← hleft,← hright,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,
      starRingEnd_apply,Complex.star_def,Complex.conj_ofReal,mul_assoc]
  rw [he L T,he T L,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hC,abs_of_pos hD]
  calc
    _ ≤ C*D*(R + 2*(X/C)*(Y/D)*((r+w:ℕ):ℝ)/k) :=
      mul_le_mul_of_nonneg_left hxy (mul_nonneg hC.le hD.le)
    _ = _ := by
      have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
      change _ = C*D*R + 2*X*Y*(((r+w:ℕ):ℝ)/k)
      field_simp [hC.ne',hD.ne',hk₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gap
end
