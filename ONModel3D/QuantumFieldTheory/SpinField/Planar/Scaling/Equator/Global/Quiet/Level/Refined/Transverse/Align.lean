module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates aligned with the centers of two circles. Fixing
both distances fixes the first coordinate and the absolute value
of the second one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

def align (c p z : ℂ) := (z-c) * conj (p-c)
def back (c p z : ℂ) := z / conj (p-c) + c

theorem back_align (h : p ≠ c) (z : ℂ) : back c p (align c p z) = z := by
  have hn : conj (p-c) ≠ 0 := by
    rw [← norm_pos_iff,Complex.norm_conj,norm_pos_iff]
    exact sub_ne_zero.mpr h
  rw [back,align,mul_div_cancel_right₀ _ hn,sub_add_cancel]

theorem align_back (h : p ≠ c) (z : ℂ) : align c p (back c p z) = z := by
  have hn : conj (p-c) ≠ 0 := by
    rw [← norm_pos_iff,Complex.norm_conj,norm_pos_iff]
    exact sub_ne_zero.mpr h
  rw [align,back,add_sub_cancel_right,div_mul_cancel₀ _ hn]

theorem align_norm (c p z : ℂ) : ‖align c p z‖ = dist z c * dist p c := by
  rw [align,norm_mul,Complex.norm_conj,dist_eq_norm,dist_eq_norm]

theorem align_dist (c p z x : ℂ) :
    dist (align c p z) (align c p x) = dist z x * dist p c := by
  rw [dist_eq_norm,align,align,← sub_mul,sub_sub_sub_cancel_right,
    norm_mul,Complex.norm_conj,dist_eq_norm,dist_eq_norm]

theorem align_re (c p z : ℂ) :
    2*(align c p z).re = dist z c ^ 2 + dist p c ^ 2 - dist z p ^ 2 := by
  simp only [align,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

theorem equal_rays (h₁ : u.re = v.re) (h₂ : ‖u‖ = ‖v‖) : u = v ∨ u = conj v := by
  have hi : u.im^2 = v.im^2 := by
    have he := congrArg (fun t : ℝ => t^2) h₂
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,h₁] at he
    linarith only [he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h|h
  · exact .inl (Complex.ext h₁ h)
  exact .inr (Complex.ext (by rw [Complex.conj_re,h₁]) (by rw [Complex.conj_im,h]))

theorem two_points (h : p ≠ c) (h₁ : dist x p = dist z p) (h₂ : dist x c = dist z c) :
    x = z ∨ x = back c p (conj (align c p z)) := by
  have he : (align c p x).re = (align c p z).re := by
    have ht := align_re c p x
    rw [h₁,h₂] at ht
    linarith only [align_re c p z,ht]
  have hn : ‖align c p x‖ = ‖align c p z‖ := by rw [align_norm,align_norm,h₂]
  rcases equal_rays he hn with hm|hm
  · left
    simpa only [back_align h] using congrArg (back c p) hm
  right
  simpa only [back_align h] using congrArg (back c p) hm

theorem finite_common {a b : ℂ × ℝ} (h : a ≠ b) :
    (sphere a.1 a.2 ∩ sphere b.1 b.2).Finite := by
  classical
  rcases (sphere a.1 a.2 ∩ sphere b.1 b.2).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he]
    exact finite_empty
  have hl := mem_sphere.mp hz.1
  have hr := mem_sphere.mp hz.2
  have hd : b.1 ≠ a.1 := by
    intro e
    rw [e] at hr
    exact h (Prod.ext e.symm (hl.symm.trans hr))
  refine ((finite_singleton (back a.1 b.1 (conj (align a.1 b.1 z)))).insert z).subset ?_
  intro x hx
  exact two_points hd ((mem_sphere.mp hx.2).trans hr.symm) ((mem_sphere.mp hx.1).trans hl.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
