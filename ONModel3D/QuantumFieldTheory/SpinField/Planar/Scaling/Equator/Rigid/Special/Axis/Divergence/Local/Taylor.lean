module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Smearing with a test and its time derivatives. A real time shift of
the state is absorbed by a Taylor polynomial of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock)
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operators of a test and of its successive time derivatives. -/
structure Smear (C : ℂ → E →L[ℂ] E) (S : ℕ → E →L[ℂ] E) (a : ℕ → ℝ) : Prop where
  bound : ∀ j, ‖S j‖ ≤ a j
  shift : ∀ j x (r : ℝ), HasDerivAt (fun u : ℝ => S j (C u x)) (-(S (j+1) (C r x))) r

/-- The Taylor polynomial of the test, with complex time shift. -/
def expand (S : ℕ → E →L[ℂ] E) (n : ℕ) (r : ℂ) (x : E) : E :=
  ∑ j ∈ range n, (r^j / (j.factorial:ℂ)) • S j x

variable {C : ℂ → E →L[ℂ] E} {Ω : E} {S : ℕ → E →L[ℂ] E} {a : ℕ → ℝ}

omit [CompleteSpace E] in
theorem Smear.nonneg (h : Smear C S a) (j : ℕ) : 0 ≤ a j := (norm_nonneg _).trans (h.bound j)

omit [CompleteSpace E] in
private theorem Smear.step (h : Smear C S a) (n : ℕ) (x : E) (r : ℝ) :
    HasDerivAt (fun u : ℝ => expand S (n+1) u (C u x))
      (-(((r:ℂ)^n / (n.factorial:ℂ)) • S (n+1) (C r x))) r := by
  induction n with
  | zero =>
    have hh := h.shift 0 x r
    simpa [expand] using! hh
  | succ n ih =>
    have hp : HasDerivAt (fun u : ℝ => (u:ℂ)^(n+1) / ((n+1).factorial:ℂ))
        ((r:ℂ)^n / (n.factorial:ℂ)) r := by
      have hd := ((hasDerivAt_pow (n+1) (r:ℂ)).comp_ofReal).div_const ((n+1).factorial:ℂ)
      refine hd.congr_deriv ?_
      have : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hs := ih.add (hp.smul (h.shift (n+1) x r))
    refine (hs.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun u => ?_)
    · rw [smul_neg]
      abel
    · change expand S (n+1+1) u (C u x) = expand S (n+1) u (C u x) + _
      rw [expand,sum_range_succ]
      rfl

/-- Shifting the state costs one factor of the shift for each derivative. -/
theorem Smear.taylor (h : Smear C S a) (hc : Clock C Ω) (n : ℕ) (x : E) (r : ℝ) :
    ‖expand S (n+1) r (C r x) - S 0 x‖ ≤ |r|^(n+1) / n.factorial * a (n+1) * ‖x‖ := by
  let F (u : ℝ) := expand S (n+1) u (C u x)
  have h₀ : F 0 = S 0 x := by
    simp only [F,expand,Complex.ofReal_zero,hc.zero,one_apply_eq_self]
    rw [sum_range_succ',sum_eq_zero fun j _ => by rw [zero_pow j.succ_ne_zero,zero_div,zero_smul]]
    simp
  have hb (u : ℝ) (hu : u ∈ segment ℝ 0 r) :
      ‖-(((u:ℂ)^n / (n.factorial:ℂ)) • S (n+1) (C u x))‖ ≤ |r|^n / n.factorial * a (n+1) * ‖x‖ := by
    have hu' : |u| ≤ |r| := by
      obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hu
      rw [smul_zero,zero_add,smul_eq_mul,abs_mul,abs_of_nonneg hq]
      exact mul_le_of_le_one_left (abs_nonneg r) (by linarith only [hp,hpq])
    have hx : ‖S (n+1) (C u x)‖ ≤ a (n+1) * ‖x‖ :=
      ((S (n+1)).le_of_opNorm_le (h.bound _) _).trans (mul_le_mul_of_nonneg_left
        (((C u).le_of_opNorm_le (hc.bound (by simp)) x).trans_eq (one_mul _)) (h.nonneg _))
    rw [norm_neg,norm_smul,norm_div,norm_pow,Complex.norm_real,Complex.norm_natCast,Real.norm_eq_abs,
      mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu' n)
      (by positivity)) hx (norm_nonneg _) (by positivity)
  have hd := (convex_segment (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (fun u _ => (h.step n x u).hasDerivWithinAt) hb
    (left_mem_segment ℝ 0 r) (right_mem_segment ℝ 0 r)
  rw [h₀,sub_zero,Real.norm_eq_abs] at hd
  refine hd.trans_eq ?_
  ring

omit [CompleteSpace E] in
theorem Smear.expand_bound (h : Smear C S a) (n : ℕ) (r : ℂ) (x : E) :
    ‖expand S n r x‖ ≤ (∑ j ∈ range n, ‖r‖^j / j.factorial * a j) * ‖x‖ := by
  rw [expand,sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul,norm_div,norm_pow,Complex.norm_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((S j).le_of_opNorm_le (h.bound j) x) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
