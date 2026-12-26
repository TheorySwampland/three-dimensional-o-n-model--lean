module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Radial

/-! The three-color expansion, including arbitrary inserted spins. The
coefficient weights include the ordinary edge and field-leg factorials
through the exponential series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open MeasureTheory LeeYang PhaseDiagram
open Stiffness.Spectator (soup_character exponent unit)
open Weight

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem read_radial (hf : 0 ≤ f) (p : Degree V) :
    (paired A f p).read (radial A) =
      ENNReal.ofReal (∫ σ, monomial A p σ * Real.exp (A.action f σ) ∂prior V N) := by
  let χ (l : Link V E) (σ : V → Spin N) : ℂ := monomial A (ends A l) σ
  let ψ (m : Degree V) (σ : V → Spin N) : ℂ :=
    ((monomial A m σ * Real.exp (exterior A σ) : ℝ) : ℂ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_exterior A).rexp.continuousOn
  have hχ (l : Link V E) : Measurable (χ l) :=
    (Complex.continuous_ofReal.comp (continuous_monomial A _)).measurable
  have hψ (m : Degree V) : Measurable (ψ m) :=
    (Complex.continuous_ofReal.comp ((continuous_monomial A m).mul (continuous_exterior A).rexp)).measurable
  have h1 (l : Link V E) (σ : V → Spin N) : ‖χ l σ‖ ≤ 1 := by
    unfold χ
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_monomial_le A _ _
  have h2 (m : Degree V) (σ : V → Spin N) : ‖ψ m σ‖ ≤ C := by
    unfold ψ
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_monomial_le A _ _)).trans
      (hC σ (Set.mem_univ _))
  have hs (m : Degree V) (l : Link V E) (σ : V → Spin N) :
      ψ (m + ends A l) σ = ψ m σ * χ l σ := by
    simp only [ψ, χ, monomial_add, Complex.ofReal_mul]
    ring
  have hH (m : Degree V) : ∫ σ, ψ m σ ∂prior V N = initial A m := by
    simp only [ψ, integral_complex_ofReal, initial]
  have hr := soup_character (μ := ends A) (linkRate_nonneg A f hf) hχ hψ h1 h2 hs
    (initial_nonneg A) hH p
  have he (σ : V → Spin N) : ψ p σ * Complex.exp (exponent (linkRate A f) χ σ) =
      ((monomial A p σ * Real.exp (A.action f σ) : ℝ) : ℂ) := by
    rw [← action_split A f σ, Real.exp_add, ← mul_assoc]
    simp only [ψ, exponent, χ, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_exp]
  simp only [he, integral_complex_ofReal, Complex.ofReal_re, initial_eq] at hr
  exact hr

/-- The common normalized radial weight for all choices of visible insertions. -/
def normalizedRadial (f : V → ℝ) (m : V → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (LeeYang.partition (A.action f))⁻¹ * radial A m

theorem paired_mean (hf : 0 ≤ f) (p : Degree V) :
    (paired A f p).read (normalizedRadial A f) =
      ENNReal.ofReal (mean (A.action f) (monomial A p)) := by
  have hZ : 0 < LeeYang.partition (A.action f) := LeeYang.partition_pos (Probe.continuous_action A f)
  unfold normalizedRadial
  rw [read_scale, read_radial A hf, mean, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_pos.mpr hZ).le]

theorem paired_finite (hf : 0 ≤ f) (p : Degree V) :
    (paired A f p).read (normalizedRadial A f) ≠ ∞ := by
  rw [paired_mean A hf]
  exact ENNReal.ofReal_ne_top

theorem paired_value (hf : 0 ≤ f) (p : Degree V) :
    ((paired A f p).read (normalizedRadial A f)).toReal =
      mean (A.action f) (monomial A p) := by
  rw [paired_mean A hf, ENNReal.toReal_ofReal (monomial_nonneg A hf p)]

/-- The unmarked part of the graph, read with prescribed extra visits. -/
def vacuum (f : V → ℝ) (m : V → ℕ) : ℝ≥0∞ :=
  (paired A f 0).read fun q => normalizedRadial A f (m + q)

theorem read_vacuum (f : V → ℝ) (P : Weight (V → ℕ)) :
    P.read (vacuum A f) = (P * paired A f 0).read (normalizedRadial A f) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
