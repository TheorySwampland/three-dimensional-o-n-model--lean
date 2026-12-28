module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Expansion

/-! A magnetic coincidence band at fixed center distance gives an exterior
polynomial. Its coefficients have a common positive majorant, independent
of the center and the center cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

variable {n : ℕ} {b : Spacing} {f : Fin n → SpinTest 2} {g : Fin n → RealTest}
    {l : Fin n → Fin 2}

/-- Coefficient of a magnetic tuple in the band, after extracting the
tensor test at the center. The magnetic cell volumes are included here. -/
def bandCoefficient (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j r : ℕ) (x : Site) (y : Fin n → Site) : ℝ :=
  b.val ^ (3*n) * (magneticBand n j r (position b ∘ Fin.cons x y) *
    ∏ i, f i (position b (y i)) (l i))

theorem band_outside (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j r : ℕ) (x : Site) (Y : Finset (Fin n → Site)) :
    Outside b j x Y (bandCoefficient b f l j r x) := by
  intro y _ hy i
  simp only [bandCoefficient, Fin.comp_cons, magneticBand_cons] at hy
  have hp := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hy).2).1).1
  have hi := Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  exact lt_of_not_ge fun h =>
    hi (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))

theorem band_coefficient_le (b : Spacing) (h : ∀ i x, |f i x (l i)| ≤ g i x)
    (j r : ℕ) (x : Site) (y : Fin n → Site) :
    |bandCoefficient b f l j r x y| ≤ b.val ^ (3*n) *
      ((1 - pairMask n r (position b ∘ y)) * magneticWeight g (position b ∘ y)) := by
  have hp := (magneticBand_mem_Icc n j r (position b ∘ Fin.cons x y)).1
  rw [bandCoefficient, abs_mul, abs_of_nonneg (pow_nonneg b.property.le _), abs_mul,
    abs_of_nonneg hp, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg b.property.le _)
  refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => h i (position b (y i)))) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (sub_nonneg.mpr (pairMask_mem_Icc n r _).2)
  rw [magneticBand, Fin.comp_cons, Fin.tail_cons]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (pairMask_mem_Icc n r _).2)
    (centerMask_mem_Icc n j _).2

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration)

/-- Integrate the entire signed exterior polynomial at once. -/
def response (b : Spacing) (k : ℕ) (W : Part → Width) (l : Fin n → Fin 2)
    (t : Fin 3 × Fin 3) (x : Site) (Y : Finset (Fin n → Site))
    (q : (Fin n → Site) → ℝ) : ℝ :=
  ∫ σ, readTensor Δ B z D b k (Insertion.pair t) W (translate x σ) *
    polynomial z b l Y q σ ∂ν.toMeasure

theorem response_eq_sum (b : Spacing) (k : ℕ) (W : Part → Width) (l : Fin n → Fin 2)
    (t : Fin 3 × Fin 3) (x : Site) (Y : Finset (Fin n → Site)) (q : (Fin n → Site) → ℝ) :
    response ν Δ B z D b k W l t x Y q =
      ∑ y ∈ Y, q y * word ν Δ B z D b k (slots W l t) (Fin.cons x y) := by
  have hi (y) := (mixedWord_integrable ν Δ B z D b k W l t x y).const_mul (q y)
  simp only [response, polynomial, Finset.mul_sum, mul_left_comm _ (q _),
    word_cons, mixedWord]
  unfold mixedWord at hi
  rw [integral_finsetSum Y (fun y _ => hi y)]
  simp only [integral_const_mul]

theorem band_center (b : Spacing) (k : ℕ) (W : Part → Width) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (j r : ℕ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3)
    (x : Site) (Y : Finset (Fin n → Site)) :
    ∑ y ∈ Y, term b f A (magneticBand n j r) l t x y *
      word ν Δ B z D b k (slots W l t) (Fin.cons x y) =
    b.val ^ 3 * (A (position b x) t.1 t.2 / 2) *
      response ν Δ B z D b k W l t x Y (bandCoefficient b f l j r x) := by
  rw [response_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [term, testWeight, bandCoefficient, Function.comp_apply, Fin.cons_zero,
    Fin.cons_succ, Nat.mul_add, Nat.mul_one, pow_add]
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
