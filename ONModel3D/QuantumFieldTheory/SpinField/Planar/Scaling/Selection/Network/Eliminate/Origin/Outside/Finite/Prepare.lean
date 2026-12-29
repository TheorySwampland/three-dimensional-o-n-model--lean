module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded rank-one preparation on each annulus outcome. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory Matrix InnerProductSpace
open Equator.Loop.Time.Light
open Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Reset
open scoped Real Matrix.Norms.L2Operator

variable {Y Z X : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X]

/-- Use the rank-one replacement when the target row is affordable.
On a discarded row, its squared norm is covered by twice the excess
of the weighted mass over the reference mass times the budget. -/
private theorem fit_one {C : ℝ} (hC : 0 ≤ C) (x y : EuclideanSpace ℂ Y) :
    ∃ (T : Matrix Y Y ℂ) (s : ℝ), ‖T‖ ≤ √(2*C) ∧ (0 ≤ s ∧ s ≤ 1) ∧
      ‖toEuclideanCLM (𝕜 := ℂ) (n := Y) T x - y‖ ^ 2 ≤
        2 * (‖y‖ ^ 2 - C * ‖x‖ ^ 2) * s := by
  by_cases h : ‖y‖ ^ 2 ≤ 2*C*‖x‖ ^ 2
  · by_cases hx : x = 0
    · have hy : y = 0 := norm_eq_zero.mp (by
        rw [hx,norm_zero] at h
        nlinarith only [h])
      exact ⟨0,0,by simp,⟨le_rfl,zero_le_one⟩,by simp [hy]⟩
    let L : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y :=
      ((‖x‖ : ℂ)^2)⁻¹ • rankOne ℂ y x
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have he : L x = y := by
      dsimp only [L]
      rw [_root_.smul_apply,rankOne_apply,inner_self_eq_norm_sq_to_K]
      change ((‖x‖ : ℂ)^2)⁻¹ • ((‖x‖ : ℂ)^2) • y = y
      exact inv_smul_smul₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx'.ne')) y
    have hn : ‖L‖ ≤ √(2*C) := by
      have hy : ‖y‖ ≤ √(2*C)*‖x‖ := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        exact h
      dsimp only [L]
      rw [norm_smul,norm_rankOne,norm_inv,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hx'.le,inv_mul_le_iff₀ (sq_pos_of_pos hx')]
      exact (mul_le_mul_of_nonneg_right hy hx'.le).trans_eq (by ring)
    refine ⟨(toEuclideanCLM (𝕜 := ℂ) (n := Y)).symm L,0,?_,⟨le_rfl,zero_le_one⟩,?_⟩
    · rwa [← l2_opNorm_toEuclideanCLM,StarAlgEquiv.apply_symm_apply]
    · simp [he]
  · refine ⟨0,1,by simp,⟨zero_le_one,le_rfl⟩,?_⟩
    rw [map_zero,_root_.zero_apply,zero_sub,norm_neg,mul_one]
    linarith only [not_le.mp h]

/-- Each column carries the square root of a conditional exterior law. -/
def attachLaw (p : Y × Z → ℝ) (b : Z → X → ℝ) :
    Matrix (Y × Z) X ℂ :=
  .of fun w x => (√(p w) : ℂ) * (√(b w.2 x) : ℂ)

omit [DecidableEq X] [Fintype X] in
private theorem row_action (T : Z → Matrix Y Y ℂ) (p : Y × Z → ℝ)
    (b : Z → X → ℝ) (z : Z) (x : X) (y : Y) :
    (controlled T * attachLaw p b) (y,z) x =
      toEuclideanCLM (𝕜 := ℂ) (n := Y) (T z)
        (amplitudeVector fun u => √(p (u,z))) y * (√(b z x) : ℂ) := by
  change _ = ((T z) *ᵥ (fun u => (√(p (u,z)) : ℂ))) y * _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,controlled_apply,attachLaw,
    Matrix.of_apply,mulVec_apply_eq_sum,sum_mul]
  exact sum_congr rfl fun u _ => by simp [ite_mul,mul_assoc]

private theorem error_identity (T : Z → Matrix Y Y ℂ) (p q : Y × Z → ℝ)
    {b : Z → X → ℝ} (hb : ∀ z x, 0 ≤ b z x) (ht : ∀ z, ∑ x, b z x = 1) :
    ‖Wave.rows X (controlled T) (Wave.embed (attachLaw p b)) - Wave.embed (attachLaw q b)‖ ^ 2 =
      ∑ z, ‖toEuclideanCLM (𝕜 := ℂ) (n := Y) (T z)
        (amplitudeVector fun u => √(p (u,z))) - amplitudeVector (fun u => √(q (u,z)))‖ ^ 2 := by
  rw [Wave.rows_embed,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun y _ => ?_
  let v := toEuclideanCLM (𝕜 := ℂ) (n := Y) (T z)
    (amplitudeVector fun u => √(p (u,z))) y
  change (∑ x, ‖(controlled T * attachLaw p b) (y,z) x -
      (√(q (y,z)) : ℂ) * (√(b z x) : ℂ)‖ ^ 2) = ‖v - (√(q (y,z)) : ℂ)‖ ^ 2
  simp only [row_action,← sub_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hb z _),← mul_sum,ht z,mul_one,v]

theorem prepare_rows {p q : Y × Z → ℝ} (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    {b : Z → X → ℝ} (hb : ∀ z x, 0 ≤ b z x) (ht : ∀ z, ∑ x, b z x = 1)
    {C δ : ℝ} (hC : 0 ≤ C)
    (he : ∀ f : Z → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      ∑ w, q w * f w.2 ≤ C * (∑ w, p w * f w.2) + 2*δ) :
    ∃ T : Matrix (Y × Z) (Y × Z) ℂ, ‖T‖ ≤ √(2*C) ∧
      ‖Wave.rows X T (Wave.embed (attachLaw p b)) - Wave.embed (attachLaw q b)‖ ^ 2 ≤ 4*δ := by
  choose T s hT hs hfit using (fun z : Z =>
    fit_one hC (amplitudeVector fun u => √(p (u,z))) (amplitudeVector fun u => √(q (u,z))))
  refine ⟨controlled T,controlled_norm_le T (Real.sqrt_nonneg _) hT,?_⟩
  rw [error_identity T p q hb ht]
  refine (sum_le_sum (s := univ) fun z _ => hfit z).trans ?_
  have h := he s hs
  simp only [Fintype.sum_prod_type_right,← sum_mul] at h
  simp only [amplitudeVector_norm_sq,Real.sq_sqrt (hp _),Real.sq_sqrt (hq _),
    mul_assoc,sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
