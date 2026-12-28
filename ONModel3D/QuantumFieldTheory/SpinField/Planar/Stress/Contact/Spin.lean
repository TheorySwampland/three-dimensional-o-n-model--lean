module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-! Finite expansion of the magnetic product at a single mesh. All positions,
including the sites inside the tensor stencil, can coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

variable {n : ℕ} {S : LatticeFamily} {b : Spacing} {f : Fin n → SpinTest 2}

private theorem inner_two (u v : SpinSpace 2) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 2, u i * v i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin 2, u i * star (v i)) = _
  simp only [star_trivial]

theorem raw_evaluation (hS : IsRawField S) (z : Spacing → Spacing)
    {g : SpinTest 2} {s : Finset Site} (hs : ∀ y ∉ s, g (position b y) = 0)
    (σ : SpinConfiguration 2) :
    (z b).val * S b σ g = ∑ j : Fin 2, ∑ y ∈ s,
      (b.val ^ 3 * g (position b y) j) * ((z b).val * (σ y).val j) := by
  have ht : HasSum (fun y => b.val ^ 3 * ⟪g (position b y), (σ y).val⟫_ℝ)
      (S b σ g) := by
    unfold position
    simpa only [mul_one] using (hS b).2 σ g
  have he := ht.unique (hasSum_sum_of_ne_finset_zero (s := s) (fun y hy => by
    rw [hs y hy, inner_zero_left, mul_zero]))
  rw [he, Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [inner_two, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Unintegrated magnetic product for fixed labels and sites. -/
def spinWord (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (y : Fin n → Site) : Observable :=
  fun σ => ∏ i, (z b).val * (σ (y i)).val (l i)

theorem raw_product (hS : IsRawField S) (z : Spacing → Spacing)
    {Y : Fin n → Finset Site} (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0)
    (σ : SpinConfiguration 2) :
    ∏ i, (z b).val * S b σ (f i) =
      ∑ l : Fin n → Fin 2, ∑ y ∈ Fintype.piFinset Y,
        ((b.val ^ 3) ^ n * ∏ i, f i (position b (y i)) (l i)) * spinWord z b l y σ := by
  simp only [raw_evaluation hS z (hy _), Fintype.prod_sum, Finset.prod_univ_sum,
    Finset.prod_mul_distrib, Fin.prod_const, spinWord]

theorem spinWord_bounded (z : Spacing → Spacing) (b : Spacing)
    (l : Fin n → Fin 2) (y : Fin n → Site) :
    IsBoundedObservable (spinWord z b l y) :=
  IsBoundedObservable.prod (fun i σ => (z b).val * (σ (y i)).val (l i))
    (fun i => (coordinate_bounded (y i) (l i)).smul _)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration)

/-- The integrand of a fixed word with one tensor. -/
def mixedWord (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (W : Part → Width) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3)
    (x : Site) (y : Fin n → Site) : Observable :=
  fun σ => readTensor Δ B z D b k (Insertion.pair t) W (translate x σ) * spinWord z b l y σ

theorem mixedWord_integrable (b : Spacing) (k : ℕ) (W : Part → Width)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) (x : Site) (y : Fin n → Site) :
    Integrable (mixedWord Δ B z D b k W l t x y) ν.toMeasure :=
  (((readTensor_bounded Δ B z D b k (Insertion.pair t) W).translate x).mul
    (spinWord_bounded z b l y)).integrable ν

theorem word_cons (b : Spacing) (k : ℕ) (W : Part → Width)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) (x : Site) (y : Fin n → Site) :
    word ν Δ B z D b k (slots W l t) (Fin.cons x y) =
      ∫ σ, mixedWord Δ B z D b k W l t x y σ ∂ν.toMeasure := by
  simp only [word, slots, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, reading,
    Function.comp_apply, mixedWord, spinWord, translate, add_zero]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
