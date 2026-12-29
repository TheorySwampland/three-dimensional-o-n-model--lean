module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-! Removing finitely many nonunit eigenvalues preserves the affine
part of a readout orbit, up to a shift by its slope. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Mark

open Module Finset

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} (P : End ℝ E) (δ : E →ₗ[ℝ] V)
    (J : ι → E →ₗ[ℝ] ℝ) (L : κ → E →ₗ[ℝ] ℝ) (factor : κ → ℝ)

theorem remove_low (hJ : ∀ i z, J i (P z) = J i z)
    (hL : ∀ i z, L i (P z) = factor i • L i z) (hfactor : ∀ i, factor i ≠ 1)
    (t : Finset κ) {y : E} {b : V}
    (hy : ∀ i, J i y = 0) (ha : ∀ n : ℕ, δ ((P^n) y) = δ y + (n:ℝ) • b) :
    ∃ z, (∀ i, J i z = 0) ∧ (∀ i ∈ t, L i z = 0) ∧
      (∀ n : ℕ, δ ((P^n) z) = δ z + (n:ℝ) • b) ∧ (b = 0 → δ z = δ y) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨y,hy,by simp,ha,fun _ => rfl⟩
  | @insert i t hi ih =>
    obtain ⟨z,hz,hzt,haz,hbz⟩ := ih
    let a := factor i
    let d := (1-a)⁻¹
    have hd : 1-a ≠ 0 := sub_ne_zero.mpr (hfactor i).symm
    let w := d • (P z - a • z)
    have hw (n : ℕ) : δ ((P^n) w) = δ ((P^n) z) + d • b := by
      have hstep : δ ((P^(n+1)) z) = δ ((P^n) z) + b := by
        rw [haz (n+1),haz n,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]
      calc
        _ = d • (δ ((P^(n+1)) z) - a • δ ((P^n) z)) := by
          dsimp only [w]
          rw [map_smul,map_smul,map_sub,map_sub,map_smul,map_smul,
            pow_succ,mul_apply_eq_comp]
        _ = d • ((1-a) • δ ((P^n) z) + b) := by
          rw [hstep,sub_smul,one_smul]
          exact congrArg (d • ·) (add_sub_right_comm _ _ _)
        _ = _ := by rw [smul_add,smul_smul,inv_mul_cancel₀ hd,one_smul]
    have hw₀ : δ w = δ z + d • b := by simpa only [pow_zero,one_apply_eq_self] using hw 0
    refine ⟨w,fun j => ?_,fun j hj => ?_,fun n => ?_,fun hb => ?_⟩
    · simp only [w,map_smul,map_sub,hJ,hz,smul_zero,sub_zero]
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · simp only [w,map_smul,map_sub,hL,a,sub_self,smul_zero]
      · simp only [w,map_smul,map_sub,hL,hzt j hj,smul_zero,sub_zero]
    · rw [hw,haz,hw₀]
      exact add_right_comm _ _ _
    · rw [hw₀,hb,smul_zero,add_zero,hbz hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Mark
end
