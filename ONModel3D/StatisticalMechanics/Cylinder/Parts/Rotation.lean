module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Flip
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Definition
import Mathlib.Tactic

/-! For a symmetric matrix, both sites of each quadratic summand
contribute the same torque. A centering along the distinguished axis
adds the rotation of the fixed linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Finset Conditional.Form
open FixedCenter.Large.Sign (Blind flip flip_other)
open LayerBridge.Capacity (Changes)
open Sign (action axis)
open Conditional (Moves bit bit_sq axis_flip)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h K : ℝ} {p : Site →+ T} {c : Fin N} {d : T → T → ℝ} {w : T → ℝ}

open Blocks (bond)
open LayerBridge.Capacity (changes_projection changes_transverse)

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_G (d : T → T → ℝ) (w : T → ℝ) (c : Fin N) (i : T) :
    Continuous (G d w c i) := by
  unfold G bond axis
  fun_prop

omit [AddCommGroup T] in
private theorem exchange (hd : ∀ i j, d i j = d j i) (c : Fin N) (i : T) (σ : T → Spin N) :
    (∑ j, ∑ k, d j k * (((Pi.single i 1 : T → ℝ) j - (Pi.single i 1 : T → ℝ) k) *
      bond axis c j k σ)) = ∑ j, 2 * d i j * bond axis c i j σ := by
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  conv => lhs; lhs; rw [sum_comm]
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hd i j]
  unfold bond
  ring

omit [AddCommGroup T] in
theorem changes_value (hd : ∀ i j, d i j = d j i) (w : T → ℝ) (hc : c ≠ 0) (i : T) :
    Changes 0 c (Pi.single i 1) (value d w) (G d w c i) := by
  intro t σ
  have hx := HasDerivAt.fun_sum (u := univ) fun j _ =>
    HasDerivAt.fun_sum (u := univ) fun k _ =>
      (Blocks.changes_inner c i j k t σ).const_mul (d j k)
  have hy := changes_transverse hc.symm (Pi.single i 1) w t σ
  refine (hx.fun_add hy).congr_deriv ?_
  rw [exchange hd]
  simp only [LeeYang.projection,Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true,G,sub_eq_add_neg]

omit [AddCommGroup T] [DecidableEq T] in
theorem G_flip (d : T → T → ℝ) (w : T → ℝ) (hc : c ≠ 0) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) :
    bit i ε * G d w c i (flip 0 ε σ) = drift d w c i σ ε := by
  have he : G d w c i (flip 0 ε σ) =
      bit i ε * axis σ i * along d c i σ - (σ i).val c * total d w i σ ε := by
    simp only [G,bond,axis_flip,flip_other _ _ _ hc,along,total,Conditional.val,
      mul_sub,sum_sub_distrib,mul_add,mul_sum]
    rw [← sub_sub,mul_comm (w i)]
    congr 1
    exact congrArg₂ (· - ·) (sum_congr rfl fun j _ => by ring)
      (sum_congr rfl fun j _ => by ring)
  rw [he,drift,mul_sub,← mul_assoc,← mul_assoc,← sq,bit_sq]
  ring

omit [AddCommGroup T] in
theorem moves_value (hd : ∀ i j, d i j = d j i) (w : T → ℝ) (hc : c ≠ 0) (i : T) :
    Moves c i (sample d w) (drift d w c i) := by
  have hx := moves_flip hc (changes_value hd w hc i)
  simp only [G_flip d w hc] at hx
  exact hx

omit [AddCommGroup T] in
theorem changes_along (d : T → T → ℝ) (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (along d c j) (fun σ => 2*d j i * axis σ i) := by
  intro t σ
  simpa only [along,axis,LeeYang.projection,Pi.single_apply,ite_mul,zero_mul,one_mul,
    sum_ite_eq',mem_univ,ite_true] using
      changes_projection hc.symm (Pi.single i 1) (fun k => 2*d j k) t σ

omit [AddCommGroup T] in
theorem changes_total (d : T → T → ℝ) (w : T → ℝ) (hc : c ≠ 0) (i j : T) (ε : T → ℤˣ) :
    Changes 0 c (Pi.single i 1) (fun σ => total d w j σ ε)
      (fun σ => -(2*d j i * (bit i ε * (σ i).val c))) := by
  intro t σ
  have hx := changes_transverse hc.symm (Pi.single i 1) (fun k => 2*d j k * bit k ε) t σ
  simpa only [total,Conditional.val,axis,LeeYang.projection,Pi.single_apply,ite_mul,zero_mul,
    one_mul,sum_ite_eq',mem_univ,ite_true,mul_assoc] using hx.add_const (w j)

omit [AddCommGroup T] in
theorem moves_form_drift (d : T → T → ℝ) (w : T → ℝ) (hc : c ≠ 0) (i j : T) :
    Moves c i (drift d w c j) (dDrift d w c i j) := by
  intro ε t σ
  exact ((Conditional.changes_axis hc i j t σ).mul (changes_along d hc i j t σ)).sub
    ((Conditional.changes_coord hc i j t σ).mul
      ((changes_total d w hc i j ε t σ).const_mul (bit j ε)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
