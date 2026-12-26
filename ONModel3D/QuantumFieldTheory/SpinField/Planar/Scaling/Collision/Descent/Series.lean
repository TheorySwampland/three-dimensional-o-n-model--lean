module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Specialize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Origin

/-! The four-source specialization. We keep the logarithmic derivative
inequality in undivided form so the argument works at degree drops. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial Stable
open scoped ComplexConjugate

variable {d : ℕ} {F : Data Bool}

theorem Strip.series_halfPlane (h : Strip d F) {x y u v : ℂ} (hx : 0 ≤ x.re)
    (hy : 0 ≤ y.re) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    HalfPlane (fun _ => True) (series d F x y u v) := by
  have cx := h.capped.addSource true true x
  have cy := cx.addSource false true y
  have cu := cy.addSource true false u
  have px := h.capped.halfPlane h.halfPlane true true hx
  have py := cx.halfPlane px false true hy
  have pu := cy.halfPlane py true false hu
  exact cu.halfPlane pu false false hv

theorem Strip.sign (h : Strip d F) (t r : ℝ) (hr : r ≠ 0) (s : ℂ) (hs : 0 < s.im) :
    (aeval s (derivative (line d (column d F t) r)) *
      conj (aeval s (line d (column d F t) r))).im ≤ 0 := by
  have hg := h.series_halfPlane (x := Complex.I) (y := -Complex.I * r)
    (u := Complex.I * t / r) (v := -Complex.I * s)
    (by simp) (by simp) (by simp [Complex.div_re]) (by simpa using hs.le)
  have he := (hg [] [] [] (by simp [Allowed]) (by simp [Good]) (by simp [Good]) false trivial).2
  simp only [gen, h.series_derivative hr t s, h.series_value hr t s, mul_assoc,
    Complex.I_mul_re, neg_nonneg] at he
  rw [aeval_derivative, aeval_line]
  exact he

theorem Strip.pencil (h : Strip d F)
    (h1 : entry F 1 0 0 1 = 1) (h2 : entry F 2 0 0 2 = 2 * (1 - (d:ℝ)⁻¹))
    (hf : ∀ m n, m ≤ d → n ≤ d →
      entry F m n n m = entry F m 0 0 m * entry F n 0 0 n)
    {t : ℝ} (ht : t ≠ -(d:ℝ)) : Pencil d (column d F t) := by
  have hs := h.edge_coeff (splits_origin (h.sign 0)) h1 h2
  exact {
    pos := h.pos
    degree := fun j _ => column_degree d F t j
    top := h.initial_ne hs hf ht
    initial := by rw [h.initial_coeff hs hf t, h.initial hs hf t]
    splits := fun r hr => splits_of_sign (h.sign t r hr) }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
