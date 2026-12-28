module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change

/-! Exact Riemann sum for one smearing. The tensor and the magnetic tests
each contribute one cell volume, with the original magnetic unit at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

variable {n : ℕ} {S : LatticeFamily} {b : Spacing} {f : Fin n → SpinTest 2}
    {A : Point 2 → Tensor} {X : Finset Site} {Y : Fin n → Finset Site}

/-- Coefficient for fixed centers, colors and polarization. -/
def term (b : Spacing) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (m : Config 2 (n+1) → ℝ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3)
    (x : Site) (y : Fin n → Site) : ℝ :=
  b.val ^ (3 * (n+1)) * testWeight f A m l t (position b ∘ Fin.cons x y)

theorem term_zero (hx : ∀ x ∉ X, A (position b x) = 0)
    (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0) (m : Config 2 (n+1) → ℝ)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) (x : Site) (y : Fin n → Site)
    (hxy : (x,y) ∉ X ×ˢ Fintype.piFinset Y) : term b f A m l t x y = 0 := by
  simp only [term, testWeight, Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
  by_cases h : x ∈ X
  · have h' : ¬∀ i, y i ∈ Y i := fun hu =>
      hxy (Finset.mem_product.mpr ⟨h, Fintype.mem_piFinset.mpr hu⟩)
    obtain ⟨i, hi⟩ := not_forall.mp h'
    have hz : ∏ j, f j (position b (y j)) (l j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hy i _ hi]; rfl)
    simp only [hz, mul_zero]
  · simp [hx x h]

theorem gridSum_term (hx : ∀ x ∉ X, A (position b x) = 0)
    (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0) (m : Config 2 (n+1) → ℝ)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) (H : (Fin (n+1) → Site) → ℝ) :
    gridSum b (testWeight f A m l t) H =
      ∑ x ∈ X, ∑ y ∈ Fintype.piFinset Y, term b f A m l t x y * H (Fin.cons x y) := by
  rw [gridSum, ← (Fin.consEquiv (fun _ : Fin (n+1) => Site)).tsum_eq]
  simp only [Fin.consEquiv_apply, ← mul_assoc]
  rw [tsum_eq_sum (s := X ×ˢ Fintype.piFinset Y), Finset.sum_product]
  · rfl
  · rintro ⟨x, y⟩ h
    exact mul_eq_zero_of_left (term_zero hx hy m l t x y h) _

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration)

theorem lattice_finite (k : ℕ) (W : Part → Width)
    (hx : ∀ x ∉ X, A (position b x) = 0) (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0)
    (m : Config 2 (n+1) → ℝ) :
    lattice ν Δ B z D b k W f A m =
      ∑ x ∈ X, ∑ l, ∑ t, ∑ y ∈ Fintype.piFinset Y, term b f A m l t x y *
        word ν Δ B z D b k (slots W l t) (Fin.cons x y) := by
  simp only [lattice, gridSum_term hx hy]
  rw [Finset.sum_comm (s := X)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem center_expansion (hS : IsRawField S) (k : ℕ) (W : Part → Width)
    (hA : IsWindow A) (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0)
    (x : Site) (σ : SpinConfiguration 2) :
    b.val ^ 3 * (readTensor Δ B z D b k (A (position b x)) W (translate x σ) *
      ∏ i, (z b).val * S b σ (f i)) =
    ∑ l, ∑ t, ∑ y ∈ Fintype.piFinset Y, term b f A (fun _ => 1) l t x y *
      mixedWord Δ B z D b k W l t x y σ := by
  rw [raw_product hS z hy σ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [readTensor_pair Δ B z D b k W _ (hA.2.1 _), Finset.sum_apply, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, term, testWeight, Function.comp_apply, Fin.cons_zero,
    Fin.cons_succ, mixedWord, pow_mul, pow_succ]
  ring

/-- No excluded neighborhood is needed for the exact identity on the lattice. -/
theorem smeared_eq_lattice (hS : IsRawField S) (b : Spacing) (k : ℕ) (W : Part → Width)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    smeared ν S Δ B z D b k W f A = lattice ν Δ B z D b k W f A (fun _ => 1) := by
  classical
  let X := (finite_position_support b hA.1).toFinset
  let Y := fun i => (finite_position_support b (hf i)).toFinset
  have hx (x) (h : x ∉ X) : A (position b x) = 0 := by
    by_contra hn
    exact h ((finite_position_support b hA.1).mem_toFinset.mpr hn)
  have hy (i y) (h : y ∉ Y i) : f i (position b y) = 0 := by
    by_contra hn
    exact h ((finite_position_support b (hf i)).mem_toFinset.mpr hn)
  rw [smeared, lattice_finite ν Δ B z D k W hx hy, tsum_eq_sum (s := X)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hi (l t y) := (mixedWord_integrable ν Δ B z D b k W l t x y).const_mul
      (term b f A (fun _ => 1) l t x y)
    rw [← integral_const_mul]
    simp only [center_expansion Δ B z D hS k W hA hy x]
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun t _ =>
      integrable_finsetSum _ fun y _ => hi l t y)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ fun y _ => hi l t y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum _ (fun y _ => hi l t y)]
    simp only [integral_const_mul, word_cons]
  · intro x h
    simp only [hx _ h, readTensor_zero, Pi.zero_apply, zero_mul, integral_zero, mul_zero]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
