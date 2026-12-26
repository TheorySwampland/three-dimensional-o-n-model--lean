module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator

/-! Give every factor in the finite stability test the same complex
coefficient. The half-plane inequality excludes cancellation at each
insertion. Neutrality gives a parity identity for all remaining words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Axis

open Collision.Stable
open scoped ComplexConjugate

variable {I : Type} {F : Data I}

def line (F : Data I) (l : List (Bool × I)) (t : ℂ) : Data I :=
  gen F (l.map fun u => (t,u))

private theorem insert_ne {a b t : ℂ} (ht : 0 < t.re) (ha : a ≠ 0)
    (hh : 0 ≤ (b * conj a).re) : a + t*b ≠ 0 := by
  intro he
  have hb : b ≠ 0 := by
    rintro rfl
    simp [ha] at he
  rw [eq_neg_of_add_eq_zero_left he,map_neg,map_mul,mul_neg,mul_left_comm b,
    Complex.mul_conj,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,mul_zero,sub_zero] at hh
  exact (neg_neg_of_pos (mul_pos ht (Complex.normSq_pos.mpr hb))).not_ge hh

theorem line_ne (h : Result F) (l : List (Bool × I)) {t : ℂ} (ht : 0 < t.re) :
    line F l t [] [] ≠ 0 := by
  induction l with
  | nil => exact h.vacuum.trans_ne one_ne_zero
  | cons a l ih =>
    have hl : Allowed (fun _ => True) (l.map fun u => (t,u)) := by
      intro u hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      exact ⟨ht.le,trivial⟩
    rcases a with ⟨s,x⟩
    have ha := h.halfPlane _ [] [] hl (by simp [Good]) (by simp [Good]) x trivial
    cases s
    · exact insert_ne ht ih ha.2
    · exact insert_ne ht ih ha.1

theorem line_neg (h : Symmetric F) (l : List (Bool × I)) (t : ℂ) (p n : List I) :
    line F l (-t) p n = (-1:ℂ)^p.length * (-1:ℂ)^n.length * line F l t p n := by
  induction l generalizing p n with
  | nil =>
    change F p n = _ * F p n
    by_cases he : p.length = n.length
    · rw [he,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
    · rw [h.neutral p n he,mul_zero]
  | cons a l ih =>
    rcases a with ⟨s,x⟩
    cases s
    · change line F l (-t) p n + -t * line F l (-t) p (x::n) =
        _ * (line F l t p n + t * line F l t p (x::n))
      rw [ih,ih,List.length_cons,pow_succ]
      ring
    · change line F l (-t) p n + -t * line F l (-t) (x::p) n =
        _ * (line F l t p n + t * line F l t (x::p) n)
      rw [ih,ih,List.length_cons,pow_succ]
      ring

theorem line_axis (h : Result F) (l : List (Bool × I)) (t : ℂ)
    (hz : line F l t [] [] = 0) : t.re = 0 := by
  rcases lt_trichotomy t.re 0 with ht | ht | ht
  · apply False.elim
    apply line_ne h l (t := -t) (by rw [Complex.neg_re]; exact neg_pos.mpr ht)
    rw [line_neg h.symmetric,hz,mul_zero]
  · exact ht
  · exact (line_ne h l ht hz).elim

theorem line_entire (F : Data I) (l : List (Bool × I)) (p n : List I) :
    Differentiable ℂ (fun t => line F l t p n) := by
  induction l generalizing p n with
  | nil => exact differentiable_const _
  | cons a l ih =>
    rcases a with ⟨s,x⟩
    cases s
    · exact (ih p n).add (differentiable_id.mul (ih p (x::n)))
    · exact (ih p n).add (differentiable_id.mul (ih (x::p) n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Axis
end
