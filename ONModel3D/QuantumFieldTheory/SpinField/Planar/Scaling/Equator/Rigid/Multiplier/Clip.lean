module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Rim
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith

/-! One-sided polynomial approximation on the two boundary segments.
To divide by the height at an endpoint, replace it by a positive
continuous denominator only where the target is already small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set Polynomial

variable {F : ℝ → ℝ} {a b ε r : ℝ}

theorem height_mem (hr : r ∈ Icc (0 : ℝ) 1) : height r ∈ Icc (0 : ℝ) 1 := by
  have h := Complex.abs_im_le_norm (rim r)
  rw [rim_im, abs_neg, rim_norm hr] at h
  exact ⟨by unfold height; positivity, (le_abs_self _).trans h⟩

theorem polynomial_above (h : ContinuousOn F (Icc a b)) (he : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc a b, p.eval x - F x ∈ Ioo ε (3 * ε) := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b F h ε he
  refine ⟨q + C (2 * ε), fun x hx => ?_⟩
  rw [eval_add, eval_C]
  obtain ⟨hm, hp⟩ := abs_lt.mp (hq x hx)
  constructor <;> linarith

private theorem divide_height (h : ContinuousOn F (Icc 0 1))
    (hl : F 0 ∈ Ioo (0 : ℝ) (4 * ε)) (hr : F 1 ∈ Ioo (0 : ℝ) (4 * ε)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, F x - height x * g x ∈ Icc 0 (4 * ε) := by
  let D := fun x => max (height x) (min (F x) (4 * ε - F x))
  have hc : ContinuousOn D (Icc (0 : ℝ) 1) :=
    continuous_height.continuousOn.sup (h.inf (continuousOn_const.sub h))
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < D x := by
    by_cases hn : x = 0 ∨ x = 1
    · have hm : F x ∈ Ioo (0 : ℝ) (4 * ε) := by
        rcases hn with rfl | rfl
        · exact hl
        exact hr
      exact (lt_min hm.1 (sub_pos.mpr hm.2)).trans_le (le_max_right _ _)
    exact (height_pos ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp hn).1),
      lt_of_le_of_ne hx.2 (not_or.mp hn).2⟩).trans_le (le_max_left _ _)
  refine ⟨fun x => F x / D x, h.div hc (fun x hx => (hp x hx).ne'), fun x hx => ?_⟩
  have hd := hp x hx
  have hle : height x ≤ D x := le_max_left _ _
  rcases hle.eq_or_lt with hx' | hx'
  · rw [hx', mul_div_cancel₀ _ hd.ne', sub_self]
    exact ⟨le_rfl, hl.1.le.trans hl.2.le⟩
  have hlt : height x < min (F x) (4 * ε - F x) :=
    (lt_max_iff.mp hx').resolve_left (lt_irrefl _)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  have h₀ := (height_mem hx).1
  have hF := h₀.trans h₁.le
  refine ⟨sub_nonneg.mpr ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hle (div_nonneg hF hd.le)).trans_eq
      (mul_div_cancel₀ _ hd.ne')
  exact (sub_le_self _ (mul_nonneg h₀ (div_nonneg hF hd.le))).trans (by linarith)

theorem polynomial_below (h : ContinuousOn F (Icc 0 1)) (he : 0 < ε)
    (hl : F 0 ∈ Ioo (0 : ℝ) (4 * ε)) (hr : F 1 ∈ Ioo (0 : ℝ) (4 * ε)) :
    ∃ q : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, F x - height x * q.eval x ∈ Icc 0 (6 * ε) := by
  obtain ⟨g, hg, hd⟩ := divide_height h hl hr
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε he
  refine ⟨p - C ε, fun x hx => ?_⟩
  rw [eval_sub, eval_C]
  obtain ⟨hm, hq⟩ := abs_lt.mp (hp x hx)
  have h' : g x - (p.eval x - ε) ∈ Icc (0 : ℝ) (2 * ε) := by constructor <;> linarith
  obtain ⟨h₁, h₂⟩ := hd x hx
  obtain ⟨h₃, h₄⟩ := height_mem hx
  have hl' := mul_nonneg h₃ h'.1
  have hr' := mul_le_mul h₄ h'.2 h'.1 zero_le_one
  constructor <;> linarith only [hl', hr', h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
