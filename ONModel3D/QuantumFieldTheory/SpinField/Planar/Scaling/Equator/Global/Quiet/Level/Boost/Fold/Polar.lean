module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Spinor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The polar factors are given by the phases of the linear and antilinear parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open UniqueCFT.Cap (rotate)

namespace Spinor

private theorem entries (M : Spinor) {m n t s : ℝ}
    (h₁ : m * cos (t+s) = (M.a+M.d)/2)
    (h₂ : m * sin (t+s) = (M.c-M.b)/2)
    (h₃ : n * cos (t-s) = (M.a-M.d)/2)
    (h₄ : n * sin (t-s) = (M.c+M.b)/2)
    (hm : 0 < m-n) (hd : (m+n)*(m-n) = 1) :
    M = roll t * lean ((m-n)^2) (by positivity) * roll s := by
  rw [cos_add] at h₁
  rw [sin_add] at h₂
  rw [cos_sub] at h₃
  rw [sin_sub] at h₄
  have he : (m-n)⁻¹ = m+n := (eq_inv_of_mul_eq_one_left hd).symm
  have ext' : ∀ A B : Spinor, A.a = B.a → A.b = B.b → A.c = B.c → A.d = B.d → A = B := by
    rintro ⟨a,b,c,d,_⟩ ⟨a',b',c',d',_⟩
    simp
    exact fun a b c d => ⟨a,b,c,d⟩
  apply ext' <;> simp only [prod_a,prod_b,prod_c,prod_d,roll,lean,sqrt_sq hm.le,he]
  · linear_combination -h₁ - h₃
  · linear_combination h₂ - h₄
  · linear_combination -h₂ - h₄
  · linear_combination -h₁ + h₃

theorem polar (M : Spinor) :
    ∃ t r s : ℝ, 0 < r ∧ ∀ p, M.apply p = rotate t (boost r (rotate s p)) := by
  let z : ℂ := ⟨(M.a+M.d)/2,(M.c-M.b)/2⟩
  let w : ℂ := ⟨(M.a-M.d)/2,(M.c+M.b)/2⟩
  have h : (‖z‖+‖w‖)*(‖z‖-‖w‖) = 1 := by
    rw [← sq_sub_sq,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    dsimp [z,w]
    linear_combination M.det
  have hm : 0 < ‖z‖-‖w‖ :=
    pos_of_mul_pos_right (h.symm ▸ one_pos) (by positivity)
  let t := (z.arg+w.arg)/2
  let s := (z.arg-w.arg)/2
  have ht : t+s = z.arg := by unfold t s; ring
  have hs : t-s = w.arg := by unfold t s; ring
  have he := entries M (m := ‖z‖) (n := ‖w‖) (t := t) (s := s) (by rw [ht]; exact Complex.norm_mul_cos_arg z)
    (by rw [ht]; exact Complex.norm_mul_sin_arg z) (by rw [hs]; exact Complex.norm_mul_cos_arg w)
    (by rw [hs]; exact Complex.norm_mul_sin_arg w) hm h
  refine ⟨2*t,(‖z‖-‖w‖)^2,2*s,by positivity,fun p => ?_⟩
  exact (congrArg (fun A : Spinor => A.apply p) he).trans (by
    rw [apply_mul,apply_mul,roll_apply,roll_apply,lean_apply])

end Spinor

theorem decomposition {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ) :
    ∃ a b c : ℝ, 0 < b ∧ ∀ p,
      boost r (nullMove 0 h 0 (boost s p)) = rotate a (boost b (rotate c p)) := by
  simpa only [Spinor.apply_mul,Spinor.lean_apply,Spinor.shift_apply] using
    (Spinor.lean r hr * Spinor.shift h * Spinor.lean s hs).polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
