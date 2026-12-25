module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Definition

/-! The deficit of the contact estimate through the real component `X = sqrt 2 * s 1`, and
as four times the diagonal of the form in two pairs of windows of summable/average.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open Growth (labels)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {f : Site → ℝ}

theorem wave_part (S : Finset Site) (σ : SpinConfiguration N) :
    wave i j S f σ = part i S f σ + Complex.I * part j S f σ := by
  simp only [wave, part, coord, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- A power of the window alone is not neutral. -/
theorem corr_labels_zero (h : IsIsotropic ν) (hij : i ≠ j) (S : Finset Site) (n : ℕ) :
    ∀ P : Multiset Site, P.card + n ≠ 0 →
      corr ν.toMeasure (fun σ => labels i j P 0 σ * wave i j S f σ ^ n) = 0 := by
  induction n with
  | zero =>
    intro P hP
    simpa [corr, Growth.table] using
      Growth.table_neutral h hij (P := P) (M := 0) (by simpa using hP)
  | succ n ih =>
    intro P _
    have he (σ : SpinConfiguration N) : labels i j P 0 σ * wave i j S f σ ^ (n + 1) =
        ∑ y ∈ S, (f y : ℂ) * (labels i j (y ::ₘ P) 0 σ * wave i j S f σ ^ n) := by
      rw [pow_succ', ← mul_assoc, show wave i j S f σ = ∑ y ∈ S, (f y : ℂ) * coord i j (σ y)
        from rfl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [labels, Multiset.map_cons, Multiset.prod_cons]
      ring
    simp only [he]
    rw [corr_sum S f (F := fun y σ => labels i j (y ::ₘ P) 0 σ * wave i j S f σ ^ n)
      fun y => (Growth.Chain.continuous_labels i j (y ::ₘ P) 0).mul (by fun_prop)]
    exact Finset.sum_eq_zero fun y _ => by rw [ih _ (by simp), mul_zero]

theorem corr_wave_zero (h : IsIsotropic ν) (hij : i ≠ j) (S : Finset Site) {n : ℕ} (hn : n ≠ 0) :
    corr ν.toMeasure (fun σ => wave i j S f σ ^ n) = 0 := by
  simpa [labels] using corr_labels_zero (f := f) h hij S n 0 (by simpa using hn)

/-- The window as a finitely supported function. -/
def cut (S : Finset Site) (f : Site → ℝ) : Site →₀ ℝ := Finsupp.indicator S fun x _ => f x

theorem field_cut (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) :
    Fourth.field i (cut S f) σ = part i S f σ := by
  refine (Finsupp.sum_of_support_subset (cut S f) (Finsupp.support_indicator_subset S fun x _ => f x)
    (fun x a => a * (σ x).val i) fun _ _ => zero_mul _).trans ?_
  exact Finset.sum_congr rfl fun x hx => by rw [cut, Finsupp.indicator_of_mem hx]

/-- The deficit through the symmetric form of summable/average.md. -/
theorem deficit_form (h : IsIsotropic ν) (hij : i ≠ j) (S : Finset Site) (f : Site → ℝ) :
    deficit ν.toMeasure i j S f =
      4 * Fourth.form i j ν (cut S f) (cut S f) (cut S f) (cut S f) := by
  have hc (k : Fin N) := continuous_part (N := N) k S f
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
      corr ν.toMeasure F = ∫ σ, (F σ).re ∂ν.toMeasure :=
    (integral_re (hF.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have h2 := corr_wave_zero (f := f) h hij S two_ne_zero
  have h4 := corr_wave_zero (f := f) h hij S four_ne_zero
  rw [hre (by fun_prop)] at h2 h4
  have e2 (σ : SpinConfiguration N) : (wave i j S f σ ^ 2).re =
      part i S f σ ^ 2 - part j S f σ ^ 2 := by
    rw [wave_part, sq]; simp [sq]
  have e4 (σ : SpinConfiguration N) : (wave i j S f σ ^ 4).re =
      part i S f σ ^ 4 + part j S f σ ^ 4 - 6 * (part i S f σ ^ 2 * part j S f σ ^ 2) := by
    rw [wave_part, show ((part i S f σ : ℂ) + Complex.I * part j S f σ) ^ 4 =
      ((part i S f σ ^ 4 + part j S f σ ^ 4 - 6 * (part i S f σ ^ 2 * part j S f σ ^ 2) : ℝ) : ℂ) +
      ((4 * part i S f σ ^ 3 * part j S f σ - 4 * part i S f σ * part j S f σ ^ 3 : ℝ) : ℂ) *
        Complex.I by
        push_cast
        linear_combination (6 * (part i S f σ : ℂ) ^ 2 * (part j S f σ : ℂ) ^ 2 +
          4 * (part i S f σ : ℂ) * (part j S f σ : ℂ) ^ 3 * Complex.I +
          (part j S f σ : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  simp only [e2] at h2
  simp only [e4] at h4
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop))] at h2
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul] at h4
  have n2 (σ : SpinConfiguration N) : (wave i j S f σ * conj (wave i j S f σ)).re =
      part i S f σ ^ 2 + part j S f σ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, wave_part, Complex.normSq_apply]; simp [sq]
  have n4 (σ : SpinConfiguration N) : (wave i j S f σ ^ 2 * conj (wave i j S f σ) ^ 2).re =
      part i S f σ ^ 4 + part j S f σ ^ 4 + 2 * (part i S f σ ^ 2 * part j S f σ ^ 2) := by
    rw [← mul_pow, Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_re, wave_part,
      Complex.normSq_apply]
    simp
    ring
  rw [deficit, level, hre (by fun_prop), hre (by fun_prop)]
  simp only [n2, n4]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul]
  have hx : Fourth.form i j ν (cut S f) (cut S f) (cut S f) (cut S f) =
      (∫ σ, part i S f σ ^ 2 ∂ν.toMeasure) ^ 2 -
        ∫ σ, part i S f σ ^ 2 * part j S f σ ^ 2 ∂ν.toMeasure := by
    simp only [Fourth.form, Fourth.cross, Fourth.green, field_cut, ← sq]
    ring
  rw [hx]
  linear_combination ((∫ σ, part i S f σ ^ 2 ∂ν.toMeasure) * (-3) -
    ∫ σ, part j S f σ ^ 2 ∂ν.toMeasure) * h2 - h4 / 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
