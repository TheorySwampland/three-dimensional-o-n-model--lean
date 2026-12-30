module

public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Conformal.Modular.Tomita
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Square tables of copies of a Hilbert space for finitely many vectors.
Matrices over an algebra act on the rows and matrices over its commutant on
the columns. The diagonal vector of a family of cyclic and separating
vectors is cyclic and separating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative.Family

open ContinuousLinearMap
open UniqueCFT.Entropy.Planar
open UniqueCFT.Modular (Cyclic)

/-- Orthogonal copies of H, indexed by row and column, filling K. -/
structure Grid (ι H K : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  put : ι → ι → H →L[ℂ] K
  take_put : ∀ i k j l x, adjoint (put i k) (put j l x) = if i = j ∧ k = l then x else 0
  total : ∀ z, ∑ i, ∑ k, put i k (adjoint (put i k) z) = z

namespace Grid

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Grid ι H K) {X Y : H →L[ℂ] H} {T T' : K →L[ℂ] K} {M : VonNeumannAlgebra H} {v : ι → H}

theorem ext (h : ∀ i k x, T (S.put i k x) = T' (S.put i k x)) : T = T' :=
  ContinuousLinearMap.ext fun z => by
    rw [← S.total z]
    simp only [map_sum, h]

theorem put_inner (i k j l : ι) (x y : H) :
    inner ℂ (S.put i k x) (S.put j l y) = if i = j ∧ k = l then inner ℂ x y else 0 := by
  rw [← adjoint_inner_right, S.take_put]
  split <;> simp

theorem put_norm (i k : ι) (x : H) : ‖S.put i k x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, S.put_inner, ite_eq_left ⟨rfl,rfl⟩, ← @norm_eq_sqrt_re_inner ℂ]

def left (i j : ι) (X : H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ k, S.put i k ∘L X ∘L adjoint (S.put j k)

def right (k l : ι) (Y : H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ i, S.put i k ∘L Y ∘L adjoint (S.put i l)

theorem left_put (i j j' k : ι) (x : H) :
    S.left i j X (S.put j' k x) = if j = j' then S.put i k (X x) else 0 := by
  simp only [left, sum_apply, comp_apply, S.take_put]
  split
  · next h => simp [h, apply_ite]
  · next h => simp [h]

theorem right_put (k l i l' : ι) (x : H) :
    S.right k l Y (S.put i l' x) = if l = l' then S.put i k (Y x) else 0 := by
  simp only [right, sum_apply, comp_apply, S.take_put]
  split
  · next h => simp [h, apply_ite]
  · next h => simp [h]

theorem star_left (i j : ι) (X : H →L[ℂ] H) : star (S.left i j X) = S.left j i (star X) := by
  simp only [left, star_sum, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

theorem star_right (k l : ι) (Y : H →L[ℂ] H) : star (S.right k l Y) = S.right l k (star Y) := by
  simp only [right, star_sum, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

theorem left_right (h : X * Y = Y * X) (i j k l : ι) :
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

theorem left_mem (hX : X ∈ M) (i j : ι) : S.left i j X ∈ S.rows M :=
  S.mem_rows.mpr fun k l _ hY =>
    S.left_right (VonNeumannAlgebra.mem_commutant_iff.mp hY X hX) i j k l

theorem right_mem (hY : Y ∈ M.commutant) (k l : ι) :
    S.right k l Y ∈ (S.rows M).commutant :=
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hT => S.mem_rows.mp hT k l Y hY

/-- The entry of a matrix acting on the rows, read in the column o. -/
def entry (o : ι) (T : K →L[ℂ] K) (i j : ι) : H →L[ℂ] H :=
  adjoint (S.put i o) ∘L T ∘L S.put j o

theorem entry_put (o : ι) (hT : T ∈ S.rows M) (j k : ι) (x : H) :
    T (S.put j k x) = ∑ i, S.put i k (S.entry o T i j x) := by
  have hr := DFunLike.congr_fun (S.mem_rows.mp hT k o 1 (one_mem _)) (S.put j o x)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.right_put, ite_eq_left rfl, one_apply_eq_self] at hr
  rw [hr]
  conv_lhs => rw [← S.total (T (S.put j o x))]
  simp only [map_sum, S.right_put, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_apply_eq_self]
  rfl

theorem entry_mem (o : ι) (hT : T ∈ S.rows M) (i j : ι) : S.entry o T i j ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => ContinuousLinearMap.ext fun x => ?_
  have hr := DFunLike.congr_fun (S.mem_rows.mp hT o o Y hY) (S.put j o x)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.right_put, ite_eq_left rfl, S.entry_put o hT,
    S.entry_put o hT, map_sum] at hr
  have h' := congrArg (adjoint (S.put i o)) hr
  simp only [map_sum, S.right_put, ite_true, S.take_put, and_true, Finset.sum_ite_eq,
    Finset.mem_univ] at h'
  exact h'.symm

/-- The diagonal vector of a family. -/
def diagonal (v : ι → H) : K := ∑ i, S.put i i (v i)

theorem left_diagonal (i j : ι) (X : H →L[ℂ] H) :
    S.left i j X (S.diagonal v) = S.put i j (X (v j)) := by
  simp only [diagonal, map_sum, S.left_put, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem right_diagonal (k l : ι) (Y : H →L[ℂ] H) :
    S.right k l Y (S.diagonal v) = S.put l k (Y (v l)) := by
  simp only [diagonal, map_sum, S.right_put, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem cyclic_of_put {N : VonNeumannAlgebra K} {z₀ : K}
    (h : ∀ i k x, S.put i k x ∈ closure (Set.range fun A : N => A.val z₀)) : Cyclic N z₀ := by
  let V : Submodule ℂ K := N.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ K z₀).toLinearMap
  have hV : (V : Set K) = Set.range fun A : N => A.val z₀ := by
    ext z
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact ⟨⟨A,hA⟩,rfl⟩
    · rintro ⟨A,rfl⟩
      exact ⟨A.val,A.property,rfl⟩
  intro z
  rw [← hV] at h ⊢
  change z ∈ V.topologicalClosure
  rw [← S.total z]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => h i k _

private theorem put_closure {N : VonNeumannAlgebra K} {z₀ : K} {P : VonNeumannAlgebra H} {x : H}
    {i k : ι} (hP : Cyclic P x)
    (h : ∀ X ∈ P, S.put i k (X x) ∈ Set.range fun A : N => A.val z₀) (y : H) :
    S.put i k y ∈ closure (Set.range fun A : N => A.val z₀) := by
  refine closure_mono (Set.range_subset_iff.mpr fun X : P => h X.val X.property)
    (?_ : S.put i k y ∈ closure (Set.range (S.put i k ∘ fun X : P => X.val x)))
  rw [Set.range_comp]
  exact image_closure_subset_closure_image (S.put i k).continuous ⟨y,hP y,rfl⟩

theorem cyclic (h : ∀ i, Cyclic M (v i)) : Cyclic (S.rows M) (S.diagonal v) :=
  S.cyclic_of_put fun i k => S.put_closure (h k) fun X hX =>
    ⟨⟨_,S.left_mem hX i k⟩,S.left_diagonal i k X⟩

theorem cyclic' (h : ∀ i, Cyclic M.commutant (v i)) :
    Cyclic (S.rows M).commutant (S.diagonal v) :=
  S.cyclic_of_put fun i k => S.put_closure (h i) fun Y hY =>
    ⟨⟨_,S.right_mem hY k i⟩,S.right_diagonal k i Y⟩

end Grid
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative.Family
