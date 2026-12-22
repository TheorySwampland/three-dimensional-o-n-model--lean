module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Separated
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Integer cubes centered at ±4r along the first axis. Each diameter
is at most 2r and the inner faces are at distance 3r from the mirror.
The displacement between the two cubes has one-norm at most 14r. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Cube

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)

variable {r R M : ℕ} {x y : Site}

def center (r : ℕ) : Site := Pi.single 0 (4 * (r : ℤ))

def left (r : ℕ) : Finset Site := (box r).image fun z => -center r + z

def right (r : ℕ) : Finset Site := (box r).image fun z => center r + z

theorem card_left (r : ℕ) : (left r).card = (box r).card :=
  Finset.card_image_of_injective _ (add_right_injective _)

theorem card_right (r : ℕ) : (right r).card = (box r).card :=
  Finset.card_image_of_injective _ (add_right_injective _)

theorem coord_left (hx : x ∈ left r) :
    -5 * (r : ℤ) ≤ x 0 ∧ x 0 ≤ -3 * (r : ℤ) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  have h := (box_mem_iff _ _).mp hu 0
  simp only [center,Pi.add_apply,Pi.neg_apply,Pi.single_eq_same]
  omega

theorem coord_right (hy : y ∈ right r) :
    3 * (r : ℤ) ≤ y 0 ∧ y 0 ≤ 5 * (r : ℤ) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have h := (box_mem_iff _ _).mp hv 0
  simp only [center,Pi.add_apply,Pi.single_eq_same]
  omega

theorem subset_left (hr : 5*r ≤ R) : left r ⊆ box R := by
  intro _ hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  apply (box_mem_iff _ _).mpr
  intro i
  have h := (box_mem_iff _ _).mp hu i
  simp only [center,Pi.add_apply,Pi.neg_apply,Pi.single_apply]
  split <;> omega

theorem subset_right (hr : 5*r ≤ R) : right r ⊆ box R := by
  intro _ hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  apply (box_mem_iff _ _).mpr
  intro i
  have h := (box_mem_iff _ _).mp hu i
  simp only [center,Pi.add_apply,Pi.single_apply]
  split <;> omega

theorem diameter {a : Site} (hx : x ∈ (box r).image fun z => a + z)
    (hy : y ∈ (box r).image fun z => a + z) (i : Fin 3) :
    |x i - y i| ≤ 2 * (r : ℤ) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have h := (box_mem_iff _ _).mp hu i
  have k := (box_mem_iff _ _).mp hv i
  simp only [Pi.add_apply]
  rw [abs_le]
  omega

theorem diff {a : Site} (hr : 2*r ≤ R)
    (hx : x ∈ (box r).image fun z => a + z) (hy : y ∈ (box r).image fun z => a + z) :
    x - y ∈ box R := by
  apply (box_mem_iff _ _).mpr
  intro i
  have h := abs_le.mp (diameter hx hy i)
  rw [Pi.sub_apply]
  omega

theorem cross (hx : x ∈ left r) (hy : y ∈ right r) :
    6*r ≤ ((x-y) 0).natAbs ∧ (∑ i, ((x-y) i).natAbs) ≤ 14*r := by
  have h := coord_left hx
  have k := coord_right hy
  have ht (i : Fin 3) (hi : i ≠ 0) : ((x-y) i).natAbs ≤ 2*r := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have hu' := (box_mem_iff _ _).mp hu i
    have hv' := (box_mem_iff _ _).mp hv i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,center,Pi.single_eq_of_ne hi]
    omega
  have h1 := ht 1 (by decide)
  have h2 := ht 2 (by decide)
  rw [Fin.sum_univ_three]
  have he : (x-y) 0 = x 0 - y 0 := rfl
  omega

theorem card_pos (R : ℕ) : 0 < (box R).card := by
  rw [box_card]
  positivity

theorem card_le_mul (hM : 0 < M) (h : R ≤ M*r) :
    (box R).card ≤ M^3 * (box r).card := by
  rw [box_card,box_card,← mul_pow]
  exact Nat.pow_le_pow_left (show 2*R+1 ≤ M*(2*r+1) by rw [Nat.mul_add]; nlinarith) _

theorem l1_le (hx : x ∈ box r) : (∑ i, (x i).natAbs) ≤ 3*r := by
  have h := (box_mem_iff _ _).mp hx
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [Fin.sum_univ_three]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Cube
