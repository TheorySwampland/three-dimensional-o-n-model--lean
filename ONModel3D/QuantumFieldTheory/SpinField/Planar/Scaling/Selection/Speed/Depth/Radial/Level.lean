module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Basis
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the radial state before applying the operator giving the
terminal mirror reading. The heat step and that operator need not commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter Real Module.End
open Threshold (level)
open Threshold.Transport.Cut (Heat Acts)
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {x : ℝ → E} {d η A a z : ℝ} {f : ℝ → ℝ}

private theorem one_side (hη : 0 ≤ η)
    (h : ∀ u, |f u| ≤ A * exp (η * |u|)) (hs : ∀ u, f (u+1) = exp a * f u)
    (hz : f z ≠ 0) : a ≤ η := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((abs_nonneg (f 0)).trans (h 0)) (exp_pos _)
  have hi (n : ℕ) : f (z+n) = exp (a*n) * f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,hs,ih,← mul_assoc,← exp_add,mul_add,mul_one,
        add_comm a]
  have hb (n : ℕ) : exp ((a-η)*n) * |f z| ≤ A * exp (η * |z|) := by
    have h₁ := h (z+n)
    rw [hi,abs_mul,abs_of_pos (exp_pos _)] at h₁
    have h₂ := abs_add_le z (n:ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at h₂
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₂ hη)) hA)
    apply le_of_mul_le_mul_right _ (exp_pos (η*n))
    rw [mul_right_comm,← exp_add,show (a-η)*n+η*n = a*n by ring,mul_assoc,← exp_add,← mul_add]
    exact h₃
  by_contra! hlt
  have ht := (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (sub_pos.mpr hlt))).atTop_mul_const (abs_pos.mpr hz)
  obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop (A * exp (η * |z|))).exists
  exact (hb n).not_gt hn

private theorem both_sides (hη : 0 ≤ η)
    (h : ∀ u, |f u| ≤ A * exp (η * |u|)) (hs : ∀ u, f (u+1) = exp a * f u)
    (hz : f z ≠ 0) : |a| ≤ η := by
  have ht (u : ℝ) : f (-(u+1)) = exp (-a) * f (-u) := by
    have he := hs (-(u+1))
    rw [show -(u+1)+1 = -u by ring] at he
    rw [he,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  have hl := one_side (f := fun u => f (-u)) (z := -z) (A := A) hη
    (fun u => by simpa only [abs_neg] using h (-u)) ht (by simpa only [neg_neg] using hz)
  exact abs_le.mpr ⟨neg_le.mp hl,one_side hη h hs hz⟩

theorem supported (hT : T.toLinearMap.IsSymmetric) (hη : 0 ≤ η)
    (hs : ∀ u, x (u+1) = T (x u))
    (hc : ∀ u, ‖x u‖ ≤ A * exp (-(4*u) + η*|u|))
    {v : E} (hv : v ∈ level T d) (hz : ⟪x z,v⟫ ≠ 0) :
    |4-d| ≤ η := by
  let f := fun u => exp (4*u) * ⟪x u,v⟫
  have he : T v = exp (-d) • v := mem_eigenspace_iff.mp hv
  have step (u : ℝ) : f (u+1) = exp (4-d) * f u := by
    have h₁ : ⟪T (x u),v⟫ = ⟪x u,T v⟫ := hT _ _
    unfold f
    rw [hs,h₁,he,real_inner_smul_right,← mul_assoc,← mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  have cap (u : ℝ) : |f u| ≤ A * ‖v‖ * exp (η*|u|) := by
    unfold f
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm (x u) v).trans (mul_le_mul_of_nonneg_right (hc u) (norm_nonneg _)))
        (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,mul_left_comm (exp _),← exp_add,add_neg_cancel_left,mul_right_comm]
  exact both_sides hη cap step (z := z) (mul_ne_zero (exp_pos _).ne' hz)

theorem eigen (hT : Heat T) (hpos : ∀ v, 0 ≤ ⟪T v,v⟫) (hη : 0 ≤ η)
    (hs : ∀ u, x (u+1) = T (x u))
    (hc : ∀ u, ‖x u‖ ≤ A * exp (-(4*u) + η*|u|))
    (hg : ∀ d, |4-d| ≤ η → ∀ v ∈ level T d, v ≠ 0 → d = 4) (z : ℝ) :
    x (z+1) = exp (-4) • x z := by
  have ha : Acts T (fun _ => 0) (0:E) (x (z+1) - exp (-4) • x z) := by
    intro a v hv
    have he : T v = a • v := mem_eigenspace_iff.mp hv
    have hu (u : ℝ) : ⟪x (u+1),v⟫ = a * ⟪x u,v⟫ := by
      rw [hs,show ⟪T (x u),v⟫ = ⟪x u,T v⟫ from hT.symmetric _ _,he,real_inner_smul_right]
    rw [inner_sub_left,hu,real_inner_smul_left,zero_mul]
    by_cases hh : ⟪x z,v⟫ = 0
    · rw [hh,mul_zero,mul_zero,sub_zero]
    have hv' : v ≠ 0 := by rintro rfl; exact hh (inner_zero_right _)
    have hp := hpos v
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq] at hp
    have h₀ := nonneg_of_mul_nonneg_left hp (sq_pos_of_pos (norm_pos_iff.mpr hv'))
    have h₁ : 0 < a := h₀.lt_of_ne fun h => hh (by
      simpa only [sub_add_cancel,← h,zero_mul] using hu (z-1))
    have hl : v ∈ level T (-log a) := by
      unfold level
      rwa [neg_neg,exp_log h₁]
    have hlevel := hg _ (supported hT.symmetric hη hs hc hl hh) v hl hv'
    rw [← hlevel,neg_neg,exp_log h₁,sub_self]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
    simpa only [zero_mul] using ha.norm_le hT le_rfl (fun _ _ => (abs_zero).le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
