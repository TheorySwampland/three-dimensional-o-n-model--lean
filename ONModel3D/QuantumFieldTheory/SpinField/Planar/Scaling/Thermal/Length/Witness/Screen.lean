module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Penalty
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation

/-! Markov's inequality for complete spatial words. A hit is a test
of the word, while its loss is read from the terminal clock table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Arrival MeasureTheory NonGaussian.Bridge
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {d : (I → ℝ) → ℝ}
  {a b : I} {A : I → Prop} {u : ℝ}

def screen (q : I → ℝ) (a b : I) (A : I → Prop) (d : (I → ℝ) → ℝ) (u : ℝ) :=
  ∑' w, mark A w * Marked.read G q a b (fun r => if d r ≤ u then 1 else 0) w

theorem screen_le (hd : Continuous d) (q : I → ℝ) (a b : I) (A : I → Prop) (u : ℝ) :
    screen G q a b A d u ≤ visit G q a b A := by
  have hm : Measurable fun r => if d r ≤ u then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_le hd.measurable measurable_const) measurable_const measurable_const
  refine tsum_le_tsum fun w => mul_le_mul_right ?_ _
  have he := Marked.pay_read G q a b (R := ∅) (r := fun _ => 0)
    (f := fun _ _ => 0) hm (F := 1) measurable_const (fun _ _ => measurable_const)
    (by intro z; simp; split <;> simp) w
  simpa only [Finset.sum_empty,add_zero,Marked.read_one] using he

private theorem charge (hq : 0 ≤ q) (hd : Continuous d)
    (hn : ∀ r, r ≤ q → 0 ≤ d r) (a b : I) :
    Marked.total G q a b (fun r => ENNReal.ofReal (d r)) =
      ENNReal.ofReal (Chain.see G q a b d) := by
  rw [Marked.law_total _ _ _ _ hd.measurable.ennreal_ofReal,Chain.see,
    ofReal_integral_eq_lintegral_ofReal (Chain.integrable_end G hq a b hd)
      ((Marked.law_bound G a b hq).mono fun t ht => hn (t 0) ht.2)]

theorem screen_bound (hq : 0 ≤ q) (hd : Continuous d)
    (hn : ∀ r, r ≤ q → 0 ≤ d r) (hu : 0 < u) (a b : I) (A : I → Prop) :
    (visit G q a b A).toReal ≤ (screen G q a b A d u).toReal +
      Chain.see G q a b d / u := by
  let F (r : I → ℝ) := if d r ≤ u then (1:ℝ≥0∞) else 0
  have hm : Measurable F :=
    Measurable.ite (measurableSet_le hd.measurable measurable_const) measurable_const measurable_const
  have hh (r : I → ℝ) : 1 ≤ F r + ENNReal.ofReal (u⁻¹) * ENNReal.ofReal (d r) := by
    unfold F
    split
    · exact le_self_add
    · next h =>
      rw [zero_add,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hu).mpr (by rw [mul_one]; exact (not_le.mp h).le))
  have he : visit G q a b A ≤ screen G q a b A d u +
      ENNReal.ofReal (u⁻¹) * ENNReal.ofReal (Chain.see G q a b d) := by
    rw [← charge G hq hd hn a b,Marked.total,screen,← ENNReal.tsum_mul_left,← tsum_add]
    refine tsum_le_tsum fun w => ?_
    have hp := Marked.pay G q a b (R := {0}) (r := fun _ => ENNReal.ofReal (u⁻¹))
      (f := fun _ r => ENNReal.ofReal (d r)) hm (fun _ _ => hd.measurable.ennreal_ofReal)
      (fun r => by rw [Finset.sum_singleton]; exact hh r) w
    rw [Finset.sum_singleton] at hp
    unfold mark
    split
    · rw [one_mul,one_mul]
      exact hp
    · rw [zero_mul]
      exact zero_le
  have h₁ := ne_top_of_le_ne_top (visit_finite G hq) (screen_le G hd q a b A u)
  have h₂ : ENNReal.ofReal (u⁻¹) * ENNReal.ofReal (Chain.see G q a b d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h₃ : 0 ≤ Chain.see G q a b d := integral_nonneg_of_ae
    ((Marked.law_bound G a b hq).mono fun t ht => hn _ ht.2)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩) he
  rwa [ENNReal.toReal_add h₁ h₂,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₃,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le),← div_eq_inv_mul] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
