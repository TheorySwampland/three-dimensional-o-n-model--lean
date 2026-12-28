module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition

/-! # Finite expansions of XY lattice words and their position differences -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction MeasureTheory

/-- The coefficients of a slot expansion do not depend on the centers.
They pass unchanged through a list of physical forward differences. -/
theorem differences_expansion {n : ℕ} {ι : Type*} [Fintype ι] (a : Spacing)
    (I : List (Fin n × Fin 3)) (c : ι → ℝ) (F : ι → (Fin n → Site) → ℝ)
    (x : Fin n → Site) :
    differences a I (fun y => ∑ i, c i * F i y) x =
      ∑ i, c i * differences a I (F i) x := by
  induction I generalizing x with
  | nil => rfl
  | cons p I ih =>
      have step (g : (Fin n → Site) → ℝ) :
          differences a (p :: I) g x =
            (differences a I g (x + Pi.single p.1 (Pi.single p.2 1)) -
              differences a I g x) / a.val := rfl
      simp only [step, ih, ← Finset.sum_sub_distrib, Finset.sum_div, ← mul_sub, mul_div_assoc]

open QFTInfra.Lattice.MaximalCorrelation (translate)

/-- Expand each lattice reading independently, then integrate the resulting
finite family of products before taking the prescribed differences. -/
theorem differences_word_expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) {D D' : Calibration} (a : Spacing) (k : ℕ)
    {n : ℕ} {s : Fin n → Slot} {ι : Type} [Fintype ι] (t : Fin n → ι → Slot)
    (c : Fin n → ι → ℝ)
    (hr : ∀ i σ, reading Δ B z D' a k (s i) σ =
      ∑ j, c i j * reading Δ B z D a k (t i j) σ)
    (hi : ∀ (b : Fin n → ι) (y : Fin n → Site), Integrable (fun σ =>
      ∏ i, reading Δ B z D a k (t i (b i)) (translate (y i) σ)) ν.toMeasure)
    (I : List (Fin n × Fin 3)) (x : Fin n → Site) :
    differences a I (word ν Δ B z D' a k s) x =
      ∑ b : Fin n → ι, (∏ i, c i (b i)) *
        differences a I (word ν Δ B z D a k (fun i => t i (b i))) x := by
  have hw : word ν Δ B z D' a k s = fun y =>
      ∑ b : Fin n → ι, (∏ i, c i (b i)) * word ν Δ B z D a k (fun i => t i (b i)) y := by
    funext y
    simp only [word, hr, Fintype.prod_sum, Finset.prod_mul_distrib]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
    · exact fun b _ => (hi b y).const_mul _
  rw [hw]
  exact differences_expansion a I (fun b : Fin n → ι => ∏ i, c i (b i))
    (fun b => word ν Δ B z D a k (fun i => t i (b i))) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
