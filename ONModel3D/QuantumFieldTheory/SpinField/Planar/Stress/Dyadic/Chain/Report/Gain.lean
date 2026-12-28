module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Difference

/-!
# Common-motion derivatives of the logarithmic density

The comparison hypotheses concern only ordinary, undisplaced
magnetic moments at each plan and at its rigid image. The innermost
parameter always denotes the common displacement.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {L d : ℝ}

private def spacing (L : ℝ) := Real.exp (-2 * L ^ 6)

private theorem spacing_range (L : ℝ) : 0 < spacing L ∧ spacing L ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity))⟩

private theorem spacing_div (h : 64 ≤ L) {n : ℕ} (hn : n ≤ 7) :
    Real.exp (-(L ^ 7)) / spacing L ^ n ≤ Real.exp (-3 * L ^ 6 / 2) := by
  rw [spacing, ← Real.exp_natCast_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hn' : (n : ℝ) ≤ 7 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hn' (show 0 ≤ L ^ 6 by positivity),
    power_step h (show 6 < 7 by decide), show 0 ≤ L ^ 6 by positivity]

private theorem spacing_mul (h : 64 ≤ L) :
    Real.exp (L ^ 5) * spacing L ≤ Real.exp (-3 * L ^ 6 / 2) := by
  rw [spacing, ← Real.exp_add, Real.exp_le_exp]
  linarith only [power_step h (show 5 < 6 by decide), show 0 ≤ L ^ 6 by positivity]

private theorem spacing_gain (h : 64 ≤ L) :
    11 * Real.exp (-3 * L ^ 6 / 2) ≤ Real.exp (-(L ^ 6)) := by
  have hi : 11 ≤ Real.exp (L ^ 6 / 2) :=
    le_trans (by linarith only [h, power_step h (show 1 < 6 by decide)]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem gain_pair {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} (h : 64 ≤ L)
    (h₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, Step (F x) (G x) (Real.exp (L ^ 5)))
    (h₂ : Step G d (Real.exp (L ^ 5)))
    (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |F x y - F x 0| ≤ Real.exp (-(L ^ 7))) :
    |d| ≤ Real.exp (-(L ^ 6)) := by
  obtain ⟨ht, hu⟩ := spacing_range L
  refine (double_step h₁ h₂ (Real.exp_pos _).le ht hu he).trans (le_trans ?_ (spacing_gain h))
  rw [mul_div_assoc, mul_assoc (3 : ℝ)]
  linarith only [spacing_mul h, spacing_div h (show 3 ≤ 7 by decide),
    Real.exp_pos (-3 * L ^ 6 / 2)]

theorem gain_triple {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (h : 64 ≤ L)
    (h₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      Step (F x y) (G x y) (Real.exp (L ^ 5)))
    (h₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, Step (G x) (H x) (Real.exp (L ^ 5)))
    (h₃ : Step H d (Real.exp (L ^ 5)))
    (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ z ∈ Set.Icc (0 : ℝ) 1, |F x y z - F x y 0| ≤ Real.exp (-(L ^ 7))) :
    |d| ≤ Real.exp (-(L ^ 6)) := by
  obtain ⟨ht, hu⟩ := spacing_range L
  refine (triple_step h₁ h₂ h₃ (Real.exp_pos _).le ht hu he).trans (le_trans ?_ (spacing_gain h))
  rw [mul_div_assoc, mul_assoc (7 : ℝ)]
  linarith only [spacing_mul h, spacing_div h (show 7 ≤ 7 by decide)]

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {y : I × Fin 2 → ℝ}

local notation "Sensors" => I × Fin 2 → Ω → ℝ

theorem log_pair {S : ℝ → ℝ → Sensors} {G : ℝ → ℝ}
    (hy : ∑ i, (y i)^2 ≤ L ^ 4)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Comparison ν (S x t) (S x 0) L)
    (h₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, Step (fun t => Real.log (Posterior.marginal ν (S x t) y))
      (G x) (Real.exp (L ^ 5)))
    (h₂ : Step G d (Real.exp (L ^ 5))) :
    |d| ≤ Real.exp (-(L ^ 6)) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact gain_pair (F := fun x t => Real.log (Posterior.marginal ν (S x t) y))
    (h 0 h₀ 0 h₀).large h₁ h₂ fun x hx t ht => (h x hx t ht).log hy

theorem log_triple {S : ℝ → ℝ → ℝ → Sensors} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (hy : ∑ i, (y i)^2 ≤ L ^ 4)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Comparison ν (S x z t) (S x z 0) L)
    (h₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Step (fun t => Real.log (Posterior.marginal ν (S x z t) y)) (G x z) (Real.exp (L ^ 5)))
    (h₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, Step (G x) (H x) (Real.exp (L ^ 5)))
    (h₃ : Step H d (Real.exp (L ^ 5))) :
    |d| ≤ Real.exp (-(L ^ 6)) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact gain_triple (F := fun x z t => Real.log (Posterior.marginal ν (S x z t) y))
    (h 0 h₀ 0 h₀ 0 h₀).large h₁ h₂ h₃ fun x hx z hz t ht => (h x hx z hz t ht).log hy

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
