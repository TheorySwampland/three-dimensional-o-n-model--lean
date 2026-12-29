module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Definition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Under a conditional product law, averaging the distant predictor
over its own coordinate removes that coordinate from the prediction.
Forward entropy pays for the two changes of law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Distant

open Finset
open scoped Real

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The error between a local reading and a distant prediction. -/
def loss (p : X → Y → Z → ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, p x y z * (f x y - g x z)^2

/-- The distant prediction averaged using its conditional law. -/
def predict (b g : X → Z → ℝ) (x : X) : ℝ := ∑ z, b x z * g x z

omit [Fintype X] in
theorem predict_bound {b g : X → Z → ℝ} (hb : ∀ x z, 0 ≤ b x z)
    (hbm : ∀ x, (∑ z, b x z) = 1) (hg : ∀ x z, |g x z| ≤ 1) (x : X) :
    |predict b g x| ≤ 1 := by
  unfold predict
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← hbm x]
  refine sum_le_sum fun z _ => ?_
  rw [abs_mul, abs_of_nonneg (hb x z)]
  exact mul_le_of_le_one_right (hb x z) (hg x z)

omit [Fintype X] in
/-- Squared error decreases when the distant prediction is averaged
under its conditional law. -/
private theorem row_le {b g : X → Z → ℝ} (hb : ∀ x z, 0 ≤ b x z)
    (hbm : ∀ x, (∑ z, b x z) = 1) (x : X) (v : ℝ) :
    (v - predict b g x)^2 ≤ ∑ z, b x z * (v-g x z)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z => √(b x z))
    (fun z => √(b x z)*(v-g x z))
  have he (z : Z) : √(b x z)*(√(b x z)*(v-g x z)) = b x z * (v-g x z) := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hb x z)]
  simp_rw [he, mul_pow, Real.sq_sqrt (hb x _)] at h
  rw [hbm x, one_mul] at h
  simpa only [predict, mul_sub, sum_sub_distrib, ← sum_mul, hbm x, one_mul] using h

private theorem abs_sq_sub_le_four {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(u-v)^2| ≤ 4 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (u-v)]
  have h : |u-v| ≤ (2:ℝ) := (abs_sub _ _).trans (by linarith)
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Delete the distant coordinate at a cost bounded by the square root
of forward relative entropy. No reverse support condition is needed. -/
theorem bound {p : X → Y → Z → ℝ} {a f : X → Y → ℝ} {b g : X → Z → ℝ}
    (hp : ∀ x y z, 0 ≤ p x y z)
    (hpm : (∑ x, ∑ y, ∑ z, p x y z) = 1)
    (ha : ∀ x y, 0 ≤ a x y) (hb : ∀ x z, 0 ≤ b x z)
    (ham : ∀ x, (∑ y, a x y) = 1) (hbm : ∀ x, (∑ z, b x z) = 1)
    (hac : ∀ x y z, 0 < p x y z → 0 < a x y * b x z)
    (hf : ∀ x y, |f x y| ≤ 1) (hg : ∀ x z, |g x z| ≤ 1)
    {ε : ℝ}
    (hε : Variance.entropy (fun x (w : Y×Z) => p x w.1 w.2)
      (fun x w => a x w.1 * b x w.2) ≤ ε) :
    loss p f (fun x _ => predict b g x) ≤ loss p f g + 16*√ε := by
  let p' (x : X) (w : Y×Z) := p x w.1 w.2
  let r (x : X) (y : Y) (z : Z) := Variance.mass p' x * (a x y * b x z)
  have hp' (x : X) (w : Y×Z) : 0 ≤ p' x w := hp x w.1 w.2
  have hr (x : X) (y : Y) (z : Z) : 0 ≤ r x y z :=
    mul_nonneg (Variance.mass_nonneg hp' x) (mul_nonneg (ha x y) (hb x z))
  have hrm : (∑ x, ∑ y, ∑ z, r x y z) = 1 := by
    have hs (x : X) : (∑ y, ∑ z, r x y z) = Variance.mass p' x := by
      simp only [r, ← mul_assoc, ← mul_sum, hbm x, mul_one, ham x]
    simp only [hs, Variance.mass, Fintype.sum_prod_type, p', hpm]
  have hchange (k : X → Z → ℝ) (hk : ∀ x z, |k x z| ≤ 1) :
      |loss p f k - loss r f k| ≤ 8*√ε := by
    have hac' (w : X×(Y×Z)) (hw : 0 < p w.1 w.2.1 w.2.2) :
        0 < r w.1 w.2.1 w.2.2 :=
      mul_pos (hw.trans_le (Variance.le_mass hp' w.1 w.2)) (hac _ _ _ hw)
    have h := expectation_change (p := fun w : X×(Y×Z) => p w.1 w.2.1 w.2.2)
      (r := fun w => r w.1 w.2.1 w.2.2)
      (fun w => hp _ _ _) (fun w => hr _ _ _)
      (by simpa only [Fintype.sum_prod_type] using hpm)
      (by simpa only [Fintype.sum_prod_type] using hrm)
      hac' (by simpa only [Variance.entropy, Variance.likelihood, Fintype.sum_prod_type,
        r, p'] using hε) (show (0:ℝ) ≤ 4 by norm_num)
      (fun w => (f w.1 w.2.1-k w.1 w.2.2)^2) (fun w => abs_sq_sub_le_four (hf _ _) (hk _ _))
    norm_num [Fintype.sum_prod_type, loss] at h
    exact h
  have hprod : loss r f (fun x _ => predict b g x) ≤ loss r f g := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have h := mul_le_mul_of_nonneg_left (row_le (g := g) hb hbm x (f x y))
      (mul_nonneg (Variance.mass_nonneg hp' x) (ha x y))
    rw [mul_sum] at h
    simpa only [r, ← mul_assoc, ← mul_sum, ← sum_mul, hbm x, mul_one] using h
  have h1 := (abs_le.mp (hchange (fun x _ => predict b g x) (fun x _ =>
    predict_bound hb hbm hg x))).2
  have h2 := (abs_le.mp (hchange g hg)).1
  linarith only [hprod, h1, h2]

theorem exists_predictor {p : X → Y → Z → ℝ} {a f : X → Y → ℝ} {b g : X → Z → ℝ}
    (hp : ∀ x y z, 0 ≤ p x y z)
    (hpm : (∑ x, ∑ y, ∑ z, p x y z) = 1)
    (ha : ∀ x y, 0 ≤ a x y) (hb : ∀ x z, 0 ≤ b x z)
    (ham : ∀ x, (∑ y, a x y) = 1) (hbm : ∀ x, (∑ z, b x z) = 1)
    (hac : ∀ x y z, 0 < p x y z → 0 < a x y * b x z)
    (hf : ∀ x y, |f x y| ≤ 1) (hg : ∀ x z, |g x z| ≤ 1)
    {ε δ : ℝ}
    (hε : Variance.entropy (fun x (w : Y×Z) => p x w.1 w.2)
      (fun x w => a x w.1 * b x w.2) ≤ ε)
    (hδ : loss p f g ≤ δ) :
    ∃ g₀ : X → ℝ, (∀ x, |g₀ x| ≤ 1) ∧
      loss p f (fun x _ => g₀ x) ≤ δ + 16*√ε :=
  ⟨predict b g, predict_bound hb hbm hg, (bound hp hpm ha hb ham hbm hac hf hg hε).trans
    (add_le_add_left hδ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Distant
end
