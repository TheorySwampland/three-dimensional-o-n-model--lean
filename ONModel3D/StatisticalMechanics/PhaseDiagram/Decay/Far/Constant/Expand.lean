module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! Powers of a weighted sum of squares of smoothed labels against an observable. Each factor
adds two labels of one sign, so that a common bound of all tables with the final number of
labels bounds the power, arrival/remote.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window window spread spread_cons continuous_window continuous_spread)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The real part of the weighted squares of smoothed labels. -/
def mild (i j : Fin N) (B : Finset Site) (v : Site → ℝ) (f : Site → Window)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ B, v x * (window i j (f x) σ ^ 2).re

theorem continuous_mild (B : Finset Site) (v : Site → ℝ) (f : Site → Window) :
    Continuous (mild (N := N) i j B v f) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    (Complex.continuous_re.comp ((continuous_window i j (f x)).pow 2))

theorem spread_left (P M : Multiset Window) (v : Window) (σ : SpinConfiguration N) :
    spread i j (v ::ₘ P) M σ = window i j v σ * spread i j P M σ := by
  rw [spread, spread, Multiset.map_cons, Multiset.prod_cons, mul_assoc]

theorem re_square (z : ℂ) : ((z ^ 2).re : ℂ) = (z ^ 2 + conj z ^ 2) / 2 := by
  rw [Complex.re_eq_add_conj, map_pow]

theorem power_aux {inner : Window → Prop} {B : Finset Site} {v : Site → ℝ} {f : Site → Window}
    (hv : ∀ x ∈ B, 0 ≤ v x) (h1 : ∑ x ∈ B, v x = 1) (hf : ∀ x ∈ B, inner (f x))
    {Ψ : SpinConfiguration N → ℂ} (hΨ : Continuous Ψ) {s : ℕ} {b : ℝ}
    (hb : ∀ P Q : Multiset Window, (∀ g ∈ P, inner g) → (∀ g ∈ Q, inner g) → P.card + Q.card = s →
      |∫ σ, (spread i j P Q σ * Ψ σ).re ∂ν.toMeasure| ≤ b) (k : ℕ) :
    ∀ P Q : Multiset Window, (∀ g ∈ P, inner g) → (∀ g ∈ Q, inner g) → P.card + Q.card + 2 * k = s →
      |∫ σ, mild i j B v f σ ^ k * (spread i j P Q σ * Ψ σ).re ∂ν.toMeasure| ≤ b := by
  induction k with
  | zero =>
    intro P Q hP hQ hs
    simpa using hb P Q hP hQ (by omega)
  | succ k ih =>
    intro P Q hP hQ hs
    have ci (P Q : Multiset Window) : Integrable
        (fun σ => mild (N := N) i j B v f σ ^ k * (spread i j P Q σ * Ψ σ).re) ν.toMeasure :=
      (((continuous_mild B v f).pow k).mul (Complex.continuous_re.comp
        ((continuous_spread i j P Q).mul hΨ))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he (σ : SpinConfiguration N) :
        mild i j B v f σ ^ (k + 1) * (spread i j P Q σ * Ψ σ).re = ∑ x ∈ B, v x / 2 *
          (mild i j B v f σ ^ k * (spread i j (f x ::ₘ f x ::ₘ P) Q σ * Ψ σ).re +
            mild i j B v f σ ^ k * (spread i j P (f x ::ₘ f x ::ₘ Q) σ * Ψ σ).re) := by
      have h2 (x : Site) : 2 * ((window i j (f x) σ ^ 2).re * (spread i j P Q σ * Ψ σ).re) =
          (spread i j (f x ::ₘ f x ::ₘ P) Q σ * Ψ σ).re +
            (spread i j P (f x ::ₘ f x ::ₘ Q) σ * Ψ σ).re := by
        have h3 := re_square (window i j (f x) σ)
        rw [← Complex.re_ofReal_mul, h3, ← Complex.add_re, spread_left, spread_left, spread_cons,
          spread_cons, show (2:ℝ) = ((2:ℝ) : ℂ).re from (Complex.ofReal_re 2).symm]
        rw [Complex.ofReal_re, ← Complex.re_ofReal_mul]
        congr 1
        push_cast; ring
      rw [pow_succ, mul_assoc]
      nth_rewrite 2 [mild]
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_add, ← h2]
      ring
    have ic (x : Site) : Integrable (fun σ => v x / 2 *
        (mild (N := N) i j B v f σ ^ k * (spread i j (f x ::ₘ f x ::ₘ P) Q σ * Ψ σ).re +
          mild i j B v f σ ^ k * (spread i j P (f x ::ₘ f x ::ₘ Q) σ * Ψ σ).re)) ν.toMeasure :=
      ((ci _ _).add (ci _ _)).const_mul _
    simp only [he]
    rw [integral_finsetSum _ fun x _ => ic x]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x ∈ B, v x * b := sum_le_sum fun x hx => by
          rw [integral_const_mul, integral_add (ci _ _) (ci _ _), abs_mul,
            abs_of_nonneg (div_nonneg (hv x hx) zero_le_two)]
          have g1 := ih (f x ::ₘ f x ::ₘ P) Q (by simpa using ⟨hf x hx, hP⟩) hQ (by simp; omega)
          have g2 := ih P (f x ::ₘ f x ::ₘ Q) hP (by simpa using ⟨hf x hx, hQ⟩) (by simp; omega)
          have g3 := (abs_add_le _ _).trans (add_le_add g1 g2)
          calc _ ≤ v x / 2 * (b + b) :=
                mul_le_mul_of_nonneg_left g3 (div_nonneg (hv x hx) zero_le_two)
            _ = _ := by ring
      _ = b := by rw [← sum_mul, h1, one_mul]

/-- A power of the weighted squares is bounded like the tables with its number of labels. -/
theorem power_le {inner : Window → Prop} {B : Finset Site} {v : Site → ℝ} {f : Site → Window}
    (hv : ∀ x ∈ B, 0 ≤ v x) (h1 : ∑ x ∈ B, v x = 1) (hf : ∀ x ∈ B, inner (f x))
    {Ψ : SpinConfiguration N → ℂ} (hΨ : Continuous Ψ) {k : ℕ} {b : ℝ}
    (hb : ∀ P Q : Multiset Window, (∀ g ∈ P, inner g) → (∀ g ∈ Q, inner g) →
      P.card + Q.card = 2 * k → |∫ σ, (spread i j P Q σ * Ψ σ).re ∂ν.toMeasure| ≤ b) :
    |∫ σ, mild i j B v f σ ^ k * (Ψ σ).re ∂ν.toMeasure| ≤ b := by
  simpa [spread] using power_aux hv h1 hf hΨ hb k 0 0 (by simp) (by simp) (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
