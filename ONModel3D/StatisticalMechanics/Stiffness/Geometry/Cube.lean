module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Half-open cubes of the cubic lattice, their interior bonds, means over a
finite region, and the change of one coordinate in a sum over a cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a x y : Site} {n : ℕ} {i : Fin 3} {Q : Finset Site}

/-- The half-open cube with a given corner and side. -/
def cube (a : Site) (n : ℕ) : Finset Site := Fintype.piFinset fun i => Finset.Ico (a i) (a i + n)

/-- The bonds with both ends in a finite region. -/
def bondsIn (Q : Finset Site) : Finset LatticeBond :=
  (Q ×ˢ (Finset.univ : Finset (Fin 3))).filter fun e => target e ∈ Q

/-- The size of the difference along a bond. -/
def slope (u : Site → ℝ) (e : LatticeBond) : ℝ := |u (target e) - u e.1|

/-- The arithmetic mean over a finite region. -/
def mean (Q : Finset Site) (u : Site → ℝ) : ℝ := (∑ x ∈ Q, u x) / Q.card

theorem mem_cube : x ∈ cube a n ↔ ∀ i, a i ≤ x i ∧ x i < a i + n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico]

theorem mem_bondsIn {e : LatticeBond} : e ∈ bondsIn Q ↔ e.1 ∈ Q ∧ target e ∈ Q := by
  simp [bondsIn]

theorem slope_nonneg (u : Site → ℝ) (e : LatticeBond) : 0 ≤ slope u e := abs_nonneg _

theorem slope_sub_const (u : Site → ℝ) (c : ℝ) : slope (fun x => u x - c) = slope u := by
  funext e
  rw [slope, slope, sub_sub_sub_cancel_right]

theorem cube_card (a : Site) (n : ℕ) : (cube a n).card = n^3 := by
  simp [cube, Fintype.card_piFinset]

theorem cube_card_real (a : Site) (n : ℕ) : ((cube a n).card : ℝ) = (n:ℝ)^3 := by
  rw [cube_card]
  push_cast
  rfl

theorem cube_nonempty (a : Site) (hn : 0 < n) : (cube a n).Nonempty :=
  ⟨a, mem_cube.mpr fun i => ⟨le_rfl, by omega⟩⟩

theorem box_eq_cube (s : ℕ) : box s = cube (fun _ => -(s:ℤ)) (2*s+1) := by
  ext x
  rw [Pressure.box_mem_iff, mem_cube]
  refine forall_congr' fun i => ?_
  push_cast
  omega

theorem update_mem (hx : x ∈ cube a n) {t : ℤ} (ht : t ∈ Finset.Ico (a i) (a i + n)) :
    Function.update x i t ∈ cube a n := by
  refine mem_cube.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    simpa using ht
  · simpa [hj] using mem_cube.mp hx j

theorem coord_mem (hx : x ∈ cube a n) (i : Fin 3) : x i ∈ Finset.Ico (a i) (a i + n) :=
  Finset.mem_Ico.mpr (mem_cube.mp hx i)

theorem Ico_card (a : ℤ) (n : ℕ) : (Finset.Ico a (a+n)).card = n := by simp

/-- Resampling one coordinate over a side of the cube. -/
theorem sum_update (F : Site → ℝ) (i : Fin 3) :
    ∑ x ∈ cube a n, ∑ t ∈ Finset.Ico (a i) (a i + n), F (Function.update x i t) =
      n * ∑ x ∈ cube a n, F x := by
  rw [← Finset.sum_product' (f := fun x t => F (Function.update x i t))]
  calc _ = ∑ p ∈ cube a n ×ˢ Finset.Ico (a i) (a i + n), F p.1 := by
        refine Finset.sum_nbij' (fun p => (Function.update p.1 i p.2, p.1 i))
          (fun p => (Function.update p.1 i p.2, p.1 i)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          have hp := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr ⟨update_mem hp.1 hp.2, coord_mem hp.1 i⟩
        · intro p hp
          have hp := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr ⟨update_mem hp.1 hp.2, coord_mem hp.1 i⟩
        · intro p _
          simp
        · intro p _
          simp
        · intro p _
          rfl
    _ = _ := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp

/-- Exchanging one coordinate between two sites of the cube. -/
theorem sum_pair (F : Site → ℝ) (i : Fin 3) :
    ∑ x ∈ cube a n, ∑ y ∈ cube a n, F (Function.update x i (y i)) =
      (n:ℝ)^3 * ∑ x ∈ cube a n, F x := by
  rw [← Finset.sum_product' (f := fun x (y : Site) => F (Function.update x i (y i)))]
  calc _ = ∑ p ∈ cube a n ×ˢ cube a n, F p.1 := by
        refine Finset.sum_nbij' (fun p => (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)))
          (fun p => (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          have hp := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr
            ⟨update_mem hp.1 (coord_mem hp.2 i), update_mem hp.2 (coord_mem hp.1 i)⟩
        · intro p hp
          have hp := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr
            ⟨update_mem hp.1 (coord_mem hp.2 i), update_mem hp.2 (coord_mem hp.1 i)⟩
        · intro p _
          simp
        · intro p _
          simp
        · intro p _
          rfl
    _ = _ := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul, cube_card_real]

theorem mean_sub (hQ : Q.Nonempty) (u : Site → ℝ) (c : ℝ) :
    mean Q (fun x => u x - c) = mean Q u - c := by
  have : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  rw [mean, mean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem card_mul_mean (hQ : Q.Nonempty) (u : Site → ℝ) :
    (Q.card : ℝ) * mean Q u = ∑ x ∈ Q, u x := by
  have : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  rw [mean]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
