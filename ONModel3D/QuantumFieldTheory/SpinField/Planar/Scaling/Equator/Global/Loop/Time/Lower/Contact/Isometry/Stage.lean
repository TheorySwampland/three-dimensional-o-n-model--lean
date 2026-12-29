module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith

/-! Relative-time commutation gives local spacetime commutation under coordinate separation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Metric Set
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Table (translation)
open Light.Plane (rectangle mem_rectangle)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Translation H} {M : Set ℂ → VonNeumannAlgebra H}

theorem stage_apart (s r : ℝ) {D E : Set ℂ}
    (hc : ∀ X ∈ M D, ∀ Y ∈ M E,
      Commute X (T.op (slice (r-s) 0) * Y * T.op (slice (s-r) 0))) :
    Apart (stage T M s D) (stage T M r E) := by
  let e := translation T (slice (r-s) 0)
  have hneg : -(slice (r-s) 0) = slice (s-r) 0 := by
    have h := slice_add (s-r) (r-s) 0 0
    rw [show s-r+(r-s) = 0 by ring, zero_add, slice_zero,
      show UniqueCFT.Geometry.Pulse.plane 0 = 0 from rfl] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  have hbase : Apart (M D) (conjugate e (M E)) := by
    apply Apart.symm
    apply conjugate_le.mpr
    intro Y hY
    apply mem_conjugate.mpr
    change e.conjStarAlgEquiv Y ∈ (M D).commutant
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro X hX
    change X * (T.op (slice (r-s) 0) * Y * T.op (-(slice (r-s) 0))) =
      (T.op (slice (r-s) 0) * Y * T.op (-(slice (r-s) 0))) * X
    rw [hneg]
    exact (hc X hX Y hY).eq
  have hshift : translation T (slice s 0) * e = translation T (slice r 0) := by
    ext x
    change (T.op (slice s 0) * T.op (slice (r-s) 0)) x = T.op (slice r 0) x
    rw [← T.add, slice_add, zero_add, add_comm s, sub_add_cancel]
  have h := hbase.conjugate (translation T (slice s 0))
  rw [← conjugate_mul, hshift] at h
  exact h

private theorem ball_rectangle (x : ℂ) (ε : ℝ) :
    ball x ε ⊆ rectangle ⟨x.re-ε, x.im-ε⟩ ⟨x.re+ε, x.im+ε⟩ := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm (z-x)).trans hz.le)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (z-x)).trans hz.le)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  apply mem_rectangle.mpr
  change (x.re-ε ≤ z.re ∧ x.im-ε ≤ z.im) ∧ (z.re ≤ x.re+ε ∧ z.im ≤ x.im+ε)
  exact ⟨⟨by linarith only [hr.1], by linarith only [hi.1]⟩,
    by linarith only [hr.2], by linarith only [hi.2]⟩

theorem square_speed
    (hm : ∀ ⦃D E : Set ℂ⦄, D ⊆ E → M D ≤ M E)
    (hc : ∀ (s r : ℝ) (a b c d : ℂ), (|r-s| < c.re-b.re ∨ |r-s| < c.im-b.im) →
      ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
        Commute X (T.op (slice (r-s) 0) * Y * T.op (slice (s-r) 0))) :
    ∀ (s r : ℝ) (x y : ℂ), (|s-r| < |x.re-y.re| ∨ |s-r| < |x.im-y.im|) →
      ∃ D E : Set ℂ, IsOpen D ∧ x ∈ D ∧ IsOpen E ∧ y ∈ E ∧
        Apart (stage T M s D) (stage T M r E) := by
  have ordered (s r : ℝ) (x y : ℂ) (h : |r-s| < y.re-x.re ∨ |r-s| < y.im-x.im) :
      ∃ D E : Set ℂ, IsOpen D ∧ x ∈ D ∧ IsOpen E ∧ y ∈ E ∧
        Apart (stage T M s D) (stage T M r E) := by
    obtain ⟨ε, hε, hgap⟩ :
        ∃ ε : ℝ, 0 < ε ∧
          (|r-s| < (y.re-ε)-(x.re+ε) ∨ |r-s| < (y.im-ε)-(x.im+ε)) := by
      rcases h with h | h
      · exact ⟨(y.re-x.re-|r-s|)/4, by linarith only [h], Or.inl (by linarith only [h])⟩
      · exact ⟨(y.im-x.im-|r-s|)/4, by linarith only [h], Or.inr (by linarith only [h])⟩
    let a : ℂ := ⟨x.re-ε, x.im-ε⟩
    let b : ℂ := ⟨x.re+ε, x.im+ε⟩
    let c : ℂ := ⟨y.re-ε, y.im-ε⟩
    let d : ℂ := ⟨y.re+ε, y.im+ε⟩
    have hrect := stage_apart s r (hc s r a b c d hgap)
    refine ⟨ball x ε, ball y ε, isOpen_ball, mem_ball_self hε, isOpen_ball, mem_ball_self hε,
      hrect.mono ?_ ?_⟩
    · exact conjugate_mono _ (hm (ball_rectangle x ε))
    · exact conjugate_mono _ (hm (ball_rectangle y ε))
  intro s r x y hxy
  rcases hxy with hxy | hxy
  · by_cases h : x.re ≤ y.re
    · rw [abs_sub_comm s r, abs_sub_comm x.re y.re, abs_of_nonneg (sub_nonneg.mpr h)] at hxy
      exact ordered s r x y (Or.inl hxy)
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))] at hxy
      obtain ⟨E, D, he, hy, hd, hx, ha⟩ := ordered r s y x (Or.inl hxy)
      exact ⟨D, E, hd, hx, he, hy, ha.symm⟩
  · by_cases h : x.im ≤ y.im
    · rw [abs_sub_comm s r, abs_sub_comm x.im y.im, abs_of_nonneg (sub_nonneg.mpr h)] at hxy
      exact ordered s r x y (Or.inr hxy)
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))] at hxy
      obtain ⟨E, D, he, hy, hd, hx, ha⟩ := ordered r s y x (Or.inr hxy)
      exact ⟨D, E, hd, hx, he, hy, ha.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
