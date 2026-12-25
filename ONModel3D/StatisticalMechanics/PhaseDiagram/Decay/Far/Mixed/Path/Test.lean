module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Polynomial

/-! An excess of two positive signs calls for a nondecreasing test. An excess of
four calls for increasing differences. An odd cut reduces the order by one, while
an even cut preserves the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut
open MvPolynomial (X C pderiv)
open Remainder (twins ways total double weigh place integrable_phase continuous_double)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q : I → ℝ}
open Set
open scoped Polynomial

/-- The three classes of tests on the interval of possible double labels. -/
def Test (B : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, h => ∀ x ∈ Icc (-B) B, 0 ≤ h x
  | 1, h => MonotoneOn h (Icc (-B) B)
  | _ + 2, h => ∀ x y d : ℝ, -B ≤ x → x ≤ y → 0 ≤ d → y + d ≤ B →
      h (x + d) - h x ≤ h (y + d) - h y

theorem Test.even {A B : ℝ} (hAB : B ≤ A) {d : ℕ} (hd : d ≤ 1) {h : ℝ → ℝ}
    (hp : Test A (d + 1) h) : Test B (d + 1) (turn 0 (A - B) h) := by
  rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
  · change MonotoneOn h (Icc (-A) A) at hp
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    simp only [turn, ↓reduceIte]
    refine div_le_div_of_nonneg_right (add_le_add (hp ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_)
      (hp ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_)) zero_le_two <;> linarith
  · intro x y d hx hxy hd hy
    have p := hp (x + (A - B)) (y + (A - B)) d (by linarith) (by linarith) hd (by linarith)
    have m := hp (x - (A - B)) (y - (A - B)) d (by linarith) (by linarith) hd (by linarith)
    rw [add_right_comm x, add_right_comm y] at p
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub] at m
    simp only [turn, ↓reduceIte]
    linarith

theorem Test.odd {A B : ℝ} (hAB : B ≤ A) {d : ℕ} (hd : d ≤ 1) {h : ℝ → ℝ}
    (hp : Test A (d + 1) h) : Test B d (turn 1 (A - B) h) := by
  rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
  · change MonotoneOn h (Icc (-A) A) at hp
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [turn, one_ne_zero, ↓reduceIte]
    exact div_nonneg (sub_nonneg.mpr (hp ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith))) zero_le_two
  · intro x hx y hy hxy
    have p := hp (x - (A - B)) (y - (A - B)) (2 * (A - B)) (by linarith [hx.1])
      (by linarith) (by linarith) (by linarith [hy.2])
    rw [show x - (A - B) + 2 * (A - B) = x + (A - B) by ring,
      show y - (A - B) + 2 * (A - B) = y + (A - B) by ring] at p
    exact div_le_div_of_nonneg_right p zero_le_two

theorem turn_polynomial (e : ℕ) (L : ℝ) (P : ℝ[X]) :
    ∃ Q : ℝ[X], turn e L (fun x => P.eval x) = fun x => Q.eval x := by
  let A := P.comp (Polynomial.X + Polynomial.C L)
  let B := P.comp (Polynomial.X - Polynomial.C L)
  refine ⟨Polynomial.C (1 / 2) * (if e = 0 then A + B else A - B), funext fun x => ?_⟩
  unfold turn
  split_ifs <;> simp only [A, B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X] <;> ring

/-- The positivity of all tests at the given order on all remaining graphs. -/
def Valid (a : I → ℝ≥0) (d : ℕ) (R : Duration.Cut.Poly I) : Prop :=
  ∀ (q : I → ℝ), 0 ≤ q → ∀ P : ℝ[X], Test (total a q) d (fun x => P.eval x) →
    0 ≤ read g a q R (fun x => P.eval x)

variable {g} {a : I → ℝ≥0} {d : ℕ} {R T : Duration.Cut.Poly I}

omit [DecidableEq I] in
theorem Valid.zero : Valid g a d 0 := by
  intro q _ P _
  simp [read]

omit [DecidableEq I] in
theorem Valid.add (hR : Valid g a d R) (hT : Valid g a d T) : Valid g a d (R + T) := by
  intro q hq P hp
  have hi (F : Duration.Cut.Poly I) : Integrable
      (fun z => (planar (place q z) F).re * (P.eval (double a q z)) * weigh g q z) (XY.product I) :=
    integrable_phase g (F := fun z => (planar (place q z) F).re * P.eval (double a q z))
      ((continuous_table q F).mul (P.continuous.comp (continuous_double _ _))) q
  simp only [read, map_add, Complex.add_re, add_mul]
  rw [integral_add (hi R) (hi T)]
  exact add_nonneg (hR q hq P hp) (hT q hq P hp)

omit [DecidableEq I] in
theorem Valid.scale (hR : Valid g a d R) (c : ℝ≥0) : Valid g a d (C c * R) := by
  intro q hq P hp
  have he (z : I → Circle) : (planar (place q z) (C c * R)).re = c * (planar (place q z) R).re := by
    rw [map_mul, show planar (place q z) (C c) = ((c : ℝ) : ℂ) from by simp [planar]; rfl,
      Complex.re_ofReal_mul]
  simp only [read, he, mul_assoc]
  rw [integral_const_mul]
  refine mul_nonneg c.coe_nonneg ?_
  simpa only [read, mul_assoc] using hR q hq P hp

/-- Open one path, using the sign of the endpoint to choose the test. -/
theorem Valid.open_path (v : I) (hd : d ≤ 1)
    (h₀ : ∀ w : I, Valid g a (d + 1) (pderiv (Sum.inr w) R))
    (h₁ : ∀ w : I, Valid g a d (pderiv (Sum.inl w) R)) : Valid g a (d + 1) (X (Sum.inl v) * R) := by
  intro q hq P hp
  have hh (s : I → ℝ) (hs : s ≤ q) : total a s ≤ total a q :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hs x) (a x).coe_nonneg) zero_le_two
  refine start_positive g a R v P hq (fun w s hs hsq => ?_) (fun w s hs hsq => ?_)
  · obtain ⟨Q, hQ⟩ := turn_polynomial 0 (total a q - total a s) P
    have h := Test.even (hh s hsq) hd hp
    rw [hQ] at h ⊢
    exact h₀ w s hs Q h
  · obtain ⟨Q, hQ⟩ := turn_polynomial 1 (total a q - total a s) P
    have h := Test.odd (hh s hsq) hd hp
    rw [hQ] at h ⊢
    exact h₁ w s hs Q h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
