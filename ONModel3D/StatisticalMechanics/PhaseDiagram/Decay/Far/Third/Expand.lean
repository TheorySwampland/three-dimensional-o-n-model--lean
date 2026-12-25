module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Moment

/-! Tables read the powers of the real part of a weighted double label under two far legs.
Only the words of total charge zero remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window window windowed two unit window_unit spread)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- An observable of nonzero charge has mean zero. -/
theorem mean_charge (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {F : SpinConfiguration N → ℂ}
    (hF : Continuous F) {n : ℤ} (hn : n ≠ 0)
    (hc : ∀ (s : ℝ) σ, F (turn hij s σ) = Complex.exp (↑(-s) * Complex.I) ^ n * F σ) :
    ∫ σ, F σ ∂ν.toMeasure = 0 := by
  have h1 := Growth.integral_preserving (turn_preserving h hij (Real.pi / n)) hF
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have he : Complex.exp (↑(-(Real.pi / n)) * Complex.I) ^ n = -1 := by
    rw [← Complex.exp_intCast_mul]
    have : (n : ℂ) * (↑(-(Real.pi / n)) * Complex.I) = -(Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  simp only [hc, he, neg_one_mul, integral_neg] at h1
  have h2 : (2:ℂ) * ∫ σ, F σ ∂ν.toMeasure = 0 := by linear_combination -h1
  simpa using h2

theorem coord_turn (hij : i ≠ j) (s : ℝ) (σ : SpinConfiguration N) (x : Site) :
    coord i j (turn hij s σ x) = Complex.exp (↑(-s) * Complex.I) * coord i j (σ x) :=
  QuantumFieldTheory.SpinField.Critical.AngularCharge.coord_rotation hij s (σ x)

/-- The complex weighted double label. -/
def pole (i j : Fin N) (B : Finset Site) (v : Site → ℝ) (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ B, (v x : ℂ) * coord i j (σ x) ^ 2

theorem continuous_pole (B : Finset Site) (v : Site → ℝ) : Continuous (pole (N := N) i j B v) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul ((Growth.continuous_site i j x).pow 2)

theorem twin_eq (B : Finset Site) (v : Site → ℝ) (σ : SpinConfiguration N) :
    twin i j B v σ = (pole i j B v σ).re := by
  rw [twin, pole, Complex.re_sum]
  exact sum_congr rfl fun x _ => (Complex.re_ofReal_mul _ _).symm

theorem pole_turn (hij : i ≠ j) (B : Finset Site) (v : Site → ℝ) (s : ℝ) (σ : SpinConfiguration N) :
    pole i j B v (turn hij s σ) = Complex.exp (↑(-s) * Complex.I) ^ 2 * pole i j B v σ := by
  rw [pole, pole, mul_sum]
  exact sum_congr rfl fun x _ => by rw [coord_turn]; ring

/-- The cubic word of charge zero. -/
theorem cubic_integral (R : ℕ) (v : Site → ℝ) (f g : Window) :
    ∫ σ, (pole i j (box R) v σ * conj (pole i j (box R) v σ) ^ 2 *
      (window i j f σ * window i j g σ)).re ∂ν.toMeasure = cubic i j ν R v f g := by
  have hc (x y q : Site) : Continuous fun σ : SpinConfiguration N =>
      spread i j {unit x, unit x, f, g} {unit y, unit y, unit q, unit q} σ := by
    exact Duration.continuous_spread i j _ _
  have hi (x y q : Site) : Integrable (fun σ : SpinConfiguration N => v x * v y * v q *
      (spread i j {unit x, unit x, f, g} {unit y, unit y, unit q, unit q} σ).re) ν.toMeasure :=
    (continuous_const.mul (Complex.continuous_re.comp (hc x y q))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ : SpinConfiguration N) : (pole i j (box R) v σ * conj (pole i j (box R) v σ) ^ 2 *
      (window i j f σ * window i j g σ)).re = ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R,
        v x * v y * v q * (spread i j {unit x, unit x, f, g} {unit y, unit y, unit q, unit q} σ).re := by
    have h1 : pole i j (box R) v σ * conj (pole i j (box R) v σ) ^ 2 *
        (window i j f σ * window i j g σ) = ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R,
          ((v x * v y * v q : ℝ) : ℂ) *
            spread i j {unit x, unit x, f, g} {unit y, unit y, unit q, unit q} σ := by
      rw [pole, map_sum, sq, sum_mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun q _ => ?_
      simp only [spread, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, window_unit, map_mul, map_pow, Complex.conj_ofReal]
      push_cast; ring
    rw [h1, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Complex.re_sum]
    exact sum_congr rfl fun q _ => Complex.re_ofReal_mul _ _
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ => hi x y q]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ => hi x y q]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun q _ => hi x y q]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, windowed, Ratio.re_integral (hc x y q)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
