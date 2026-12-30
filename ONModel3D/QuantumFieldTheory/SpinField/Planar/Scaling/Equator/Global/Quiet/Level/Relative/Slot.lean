module

public import UniqueCFT.Entropy.Planar.Net
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.BigOperators.Fin

/-! Four copies of a Hilbert space, indexed by a row and a column. Matrices
over an algebra act on the rows, matrices over its commutant on the
columns. The two algebras are commutants of each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open ContinuousLinearMap
open UniqueCFT.Entropy.Planar

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Four orthogonal copies of H filling K. -/
structure Slot (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  put : Fin 2 → Fin 2 → H →L[ℂ] K
  take_put : ∀ i k j l x, adjoint (put i k) (put j l x) = if i = j ∧ k = l then x else 0
  total : ∀ z, ∑ i, ∑ k, put i k (adjoint (put i k) z) = z

namespace Slot

variable (S : Slot H K) {X Y : H →L[ℂ] H} {T T' : K →L[ℂ] K} {M : VonNeumannAlgebra H}

theorem ext (h : ∀ i k x, T (S.put i k x) = T' (S.put i k x)) : T = T' :=
  ContinuousLinearMap.ext fun z => by
    rw [← S.total z]
    simp only [map_sum, h]

theorem put_norm (i k : Fin 2) (x : H) : ‖S.put i k x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, S.take_put]
  simp

theorem put_inner (i k j l : Fin 2) (x y : H) :
    inner ℂ (S.put i k x) (S.put j l y) = if i = j ∧ k = l then inner ℂ x y else 0 := by
  rw [← adjoint_inner_right, S.take_put]
  split <;> simp

/-- An operator moving row j to row i. -/
def left (i j : Fin 2) (X : H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ k, S.put i k ∘L X ∘L adjoint (S.put j k)

/-- An operator moving column l to column k. -/
def right (k l : Fin 2) (Y : H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ i, S.put i k ∘L Y ∘L adjoint (S.put i l)

theorem left_put (i j j' k : Fin 2) (x : H) :
    S.left i j X (S.put j' k x) = if j = j' then S.put i k (X x) else 0 := by
  simp only [left, sum_apply, comp_apply, S.take_put]
  split
  · next h => simp [h, apply_ite]
  · next h => simp [h]

theorem right_put (k l i l' : Fin 2) (x : H) :
    S.right k l Y (S.put i l' x) = if l = l' then S.put i k (Y x) else 0 := by
  simp only [right, sum_apply, comp_apply, S.take_put]
  split
  · next h => simp [h, apply_ite]
  · next h => simp [h]

theorem star_left (i j : Fin 2) (X : H →L[ℂ] H) : star (S.left i j X) = S.left j i (star X) := by
  simp only [left, star_sum, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

theorem star_right (k l : Fin 2) (Y : H →L[ℂ] H) : star (S.right k l Y) = S.right l k (star Y) := by
  simp only [right, star_sum, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

theorem left_right (h : X * Y = Y * X) (i j k l : Fin 2) :
    S.left i j X * S.right k l Y = S.right k l Y * S.left i j X := by
  refine S.ext fun i' l' x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.right_put, S.left_put]
  by_cases hl : l = l' <;> by_cases hj : j = i'
  · rw [ite_eq_left hl, ite_eq_left hj, S.left_put, S.right_put, ite_eq_left hj, ite_eq_left hl]
    exact congrArg (S.put i k) (DFunLike.congr_fun h x)
  · rw [ite_eq_left hl, ite_eq_right hj, S.left_put, ite_eq_right hj, map_zero]
  · rw [ite_eq_right hl, ite_eq_left hj, S.right_put, ite_eq_right hl, map_zero]
  · rw [ite_eq_right hl, ite_eq_right hj, map_zero, map_zero]

/-- Matrices over the algebra acting on the rows. -/
def rows (M : VonNeumannAlgebra H) : VonNeumannAlgebra K :=
  dual {T | ∃ k l, ∃ Y ∈ M.commutant, S.right k l Y = T}

theorem mem_rows : T ∈ S.rows M ↔
    ∀ k l, ∀ Y ∈ M.commutant, T * S.right k l Y = S.right k l Y * T := by
  rw [rows, mem_dual, Set.mem_centralizer_iff]
  constructor
  · exact fun h k l Y hY => (h _ (Or.inl ⟨k,l,Y,hY,rfl⟩)).symm
  · rintro h _ (⟨k,l,Y,hY,rfl⟩ | ⟨k,l,Y,hY,he⟩)
    · exact (h k l Y hY).symm
    · rw [← star_star (S.right k l Y), star_inj, S.star_right] at he
      rw [← he]
      exact (h l k _ (star_mem hY)).symm

theorem left_mem (hX : X ∈ M) (i j : Fin 2) : S.left i j X ∈ S.rows M :=
  S.mem_rows.mpr fun k l _ hY =>
    S.left_right (VonNeumannAlgebra.mem_commutant_iff.mp hY X hX) i j k l

theorem right_mem (hY : Y ∈ M.commutant) (k l : Fin 2) :
    S.right k l Y ∈ (S.rows M).commutant :=
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hT => S.mem_rows.mp hT k l Y hY

/-- The entry of a matrix acting on the rows. -/
def entry (T : K →L[ℂ] K) (i j : Fin 2) : H →L[ℂ] H :=
  adjoint (S.put i 0) ∘L T ∘L S.put j 0

theorem entry_put (hT : T ∈ S.rows M) (j k : Fin 2) (x : H) :
    T (S.put j k x) = ∑ i, S.put i k (S.entry T i j x) := by
  have hr := DFunLike.congr_fun (S.mem_rows.mp hT k 0 1 (one_mem _)) (S.put j 0 x)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.right_put, ite_eq_left rfl, one_apply_eq_self] at hr
  rw [hr]
  conv_lhs => rw [← S.total (T (S.put j 0 x))]
  simp only [Fin.sum_univ_two, map_add, S.right_put]
  simp [entry]

theorem entry_mem (hT : T ∈ S.rows M) (i j : Fin 2) : S.entry T i j ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => ContinuousLinearMap.ext fun x => ?_
  have hr := DFunLike.congr_fun (S.mem_rows.mp hT 0 0 Y hY) (S.put j 0 x)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.right_put, ite_eq_left rfl, S.entry_put hT,
    S.entry_put hT, map_sum] at hr
  have h' := congrArg (adjoint (S.put i 0)) hr
  simp only [map_sum, S.right_put, ite_true, S.take_put, and_true, Finset.sum_ite_eq,
    Finset.mem_univ] at h'
  exact h'.symm

/-- Rows and columns exchanged. -/
def flip : Slot H K where
  put i k := S.put k i
  take_put i k j l x := (S.take_put k i l j x).trans (if_congr and_comm rfl rfl)
  total z := by
    rw [Finset.sum_comm]
    exact S.total z

theorem flip_left (i j : Fin 2) (X : H →L[ℂ] H) : S.flip.left i j X = S.right i j X := rfl

/-- The commutant acts on the columns. -/
theorem commutant_le : (S.rows M).commutant ≤ S.flip.rows M.commutant := fun T hT => by
  refine S.flip.mem_rows.mpr fun k l X hX => ?_
  rw [VonNeumannAlgebra.commutant_commutant] at hX
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (S.left_mem hX k l)).symm

end Slot
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
