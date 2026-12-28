module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A fixed grid at each pair of dyadic radii. The centers do not
depend on the bridge paths or on the finite free volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian.Encounter Critical

/-- Lower corners of the half-open children covering the macroscopic cube. -/
@[expose] noncomputable def grid (C i j : ℕ) : Finset Site :=
  (Finset.univ : Finset (Fin 3 → Fin (3 * ((C+1) * 2^(j-i))))).image
    (child (fun _ => -((C * 2^j : ℕ) : ℤ)) (2^i))

variable {C i j : ℕ} {x : Site}

theorem grid_card (C : ℕ) (hij : i ≤ j) :
    ((grid C i j).card : ℝ) ≤ (3 * ((C:ℝ)+1))^3 * ((2:ℝ)^j / 2^i)^3 := by
  have he : (2:ℝ)^j / 2^i = 2^(j-i) := by
    rw [div_eq_mul_inv,← pow_sub₀ (2 : ℝ) (by norm_num) hij]
  rw [he,← mul_pow,mul_assoc]
  unfold grid
  refine (Nat.cast_le.mpr Finset.card_image_le).trans_eq ?_
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  push_cast
  rfl

theorem grid_cover (hij : i ≤ j) (hx : x ∈ box (C * 2^j)) :
    ∃ z ∈ grid C i j, x - z ∈ box (2^i) := by
  let R := C * 2^j
  let o : Site := fun _ => -(R : ℤ)
  let L := 3 * ((C+1) * 2^(j-i))
  have hs : L * 2^i = 3 * (C+1) * 2^j := by
    rw [show L = 3 * (C+1) * 2^(j-i) from (Nat.mul_assoc ..).symm,
      Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hij]
  have ht : 2 * R < L * 2^i := by
    rw [hs,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hm : x ∈ cube o (L * 2^i) := by
    refine mem_cube.mpr fun a => ?_
    have h : -(R:ℤ) ≤ x a ∧ x a ≤ R := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx a)
    unfold o
    omega
  obtain ⟨k,hk⟩ := exists_child (one_le_pow₀ one_le_two) hm
  refine ⟨child o (2^i) k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,
    Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr ?_⟩
  have h := mem_cube.mp hk a
  simp only [Pi.sub_apply]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
