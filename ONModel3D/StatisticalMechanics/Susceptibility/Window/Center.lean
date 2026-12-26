module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Line

/-! Cauchy with the visit multiplicities, followed by averaging over the
choice of center. This removes the extra factor of the number of visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open Susceptibility.Path

variable {V E : Type}

theorem visit_cauchy (S : Finset V) (v k : V → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∑ x ∈ S, v x * k x)^2 ≤ (∑ x ∈ S, v x) * ∑ x ∈ S, v x * (k x)^2 := by
  have he (x : V) : Real.sqrt (v x) * (Real.sqrt (v x) * k x) = v x * k x := by
    rw [← mul_assoc, Real.mul_self_sqrt (hv x)]
  simpa only [he, mul_pow, fun x => Real.sq_sqrt (hv x)] using
    Finset.sum_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (v x))
      (fun x => Real.sqrt (v x) * k x)

/-- The auxiliary center z is needed only if the total visit mass vanishes. -/
theorem center_le (S : Finset V) (v f : V → ℝ) (z : V) (X B C : ℝ)
    (hv : ∀ x, 0 ≤ v x) (hf : ∀ x, 0 ≤ f x) (hC : 0 ≤ C)
    (h : ∀ j, X ≤ B + C * (∑ x ∈ S, v x) * f j) :
    X ≤ B + C * ∑ j ∈ S, v j * f j := by
  have h₀ : 0 ≤ ∑ x ∈ S, v x := Finset.sum_nonneg fun x _ => hv x
  rcases h₀.eq_or_lt with hs | hs
  · have hz := h z
    rw [← hs, mul_zero, zero_mul, add_zero] at hz
    exact hz.trans (le_add_of_nonneg_right (mul_nonneg hC
      (Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (hf x))))
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = ∑ j ∈ S, v j * X := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ S, v j * (B + C * (∑ x ∈ S, v x) * f j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hv j)
    _ = _ := by
      have he (j : V) : v j * (C * (∑ x ∈ S, v x) * f j) =
          C * (∑ x ∈ S, v x) * (v j * f j) := mul_left_comm _ _ _
      simp only [mul_add, he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring

theorem split_sq {X A r B Y : ℝ} (hB : 0 ≤ B) (hb : B ≤ 2)
    (h : |X| ≤ A*r*B + 2*A*Y) :
    X^2 ≤ 8*A^2*(r^2*B) + 8*A^2*Y^2 := by
  have h₁ : B^2 ≤ 4*B := by nlinarith only [hB, hb]
  calc
    X^2 ≤ (A*r*B + 2*A*Y)^2 := by
      rw [← sq_abs X]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    _ ≤ 2 * (A*r*B)^2 + 2 * (2*A*Y)^2 := by
      nlinarith only [sq_nonneg (A*r*B - 2*A*Y)]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (A*r))]

variable [Fintype V] [Fintype E] [DecidableEq V] {s t : E → V}

theorem legs_le (P : Route s t) (S : Finset V) : ∑ x ∈ S, P.legs x ≤ 2 := by
  apply (Finset.sum_le_univ_sum_of_nonneg P.legs_nonneg).trans
  have he := P.sum_legs fun _ => 1
  simpa only [mul_one, one_add_one_eq_two] using he.le

theorem line_sq (P : Route s t) (b : E → ℝ) (S : Finset V)
    (A r : ℝ) (f k : V → V → ℝ)
    (hf : ∀ j x, |f j x| ≤ if x ∈ S then A*r else 0)
    (he : ∀ j e, |b e - (f j (t e) - f j (s e))| ≤
      (if s e ∈ S then 2*A * k j (s e) else 0) + (if t e ∈ S then 2*A * k j (t e) else 0)) :
    (P.line b)^2 ≤ 8*A^2 * (r^2 * (∑ x ∈ S, P.legs x) +
      ∑ j ∈ S, ∑ x ∈ S, P.visit j * P.visit x * (k j x)^2) := by
  have h₀ : 0 ≤ ∑ x ∈ S, P.legs x := Finset.sum_nonneg fun x _ => P.legs_nonneg x
  have h₁ : 0 ≤ 8*A^2 := by positivity
  have h₂ (j : V) : 0 ≤ ∑ x ∈ S, P.visit x * (k j x)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.visit_nonneg _) (sq_nonneg _)
  rw [mul_add]
  simp_rw [mul_assoc (P.visit _) (P.visit _) _, ← Finset.mul_sum]
  refine center_le S P.visit _ P.start _ _ _ P.visit_nonneg h₂ h₁ fun j => ?_
  apply (split_sq h₀ (legs_le P S)
    (line_region P b S A r (f j) (k j) (hf j) (he j))).trans
  rw [mul_assoc (8*A^2) (∑ x ∈ S, P.visit x)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (visit_cauchy S P.visit (k j)
    P.visit_nonneg) h₁)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
