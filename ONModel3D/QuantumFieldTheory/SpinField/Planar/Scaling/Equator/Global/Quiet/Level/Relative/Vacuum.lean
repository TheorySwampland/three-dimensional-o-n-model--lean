module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Slot
public import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The pair of two vectors as one diagonal vector of the matrix algebra.
It is cyclic and separating when both vectors are, so the modular theory
of a single vector applies to the pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open ContinuousLinearMap
open UniqueCFT.Modular

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Both vectors are cyclic for the algebra and for its commutant. -/
structure Regular (M : VonNeumannAlgebra H) (ψ Ω : H) : Prop where
  first : Cyclic M ψ
  first' : Cyclic M.commutant ψ
  last : Cyclic M Ω
  last' : Cyclic M.commutant Ω

theorem Regular.symm {M : VonNeumannAlgebra H} {ψ Ω : H} (h : Regular M ψ Ω) :
    Regular M.commutant ψ Ω := by
  refine ⟨h.first',?_,h.last',?_⟩
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact h.first
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact h.last

namespace Slot

variable (S : Slot H K) {X Y : H →L[ℂ] H} {M : VonNeumannAlgebra H} {ψ Ω : H}

/-- The diagonal vector of the pair. -/
def pair (ψ Ω : H) : K := S.put 0 0 ψ + S.put 1 1 Ω

theorem left_pair (i j : Fin 2) (X : H →L[ℂ] H) :
    S.left i j X (S.pair ψ Ω) = S.put i j (X (if j = 0 then ψ else Ω)) := by
  rw [pair, map_add, S.left_put, S.left_put]
  fin_cases j <;> simp

theorem right_pair (k l : Fin 2) (Y : H →L[ℂ] H) :
    S.right k l Y (S.pair ψ Ω) = S.put l k (Y (if l = 0 then ψ else Ω)) := by
  rw [pair, map_add, S.right_put, S.right_put]
  fin_cases l <;> simp

private theorem cyclic_of_put {N : VonNeumannAlgebra K} {v : K}
    (h : ∀ i k x, S.put i k x ∈ closure (Set.range fun A : N => A.val v)) : Cyclic N v := by
  let V : Submodule ℂ K := N.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ K v).toLinearMap
  have hV : (V : Set K) = Set.range fun A : N => A.val v := by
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

private theorem put_closure {N : VonNeumannAlgebra K} {v : K} {P : VonNeumannAlgebra H} {x : H}
    {i k : Fin 2} (hP : Cyclic P x)
    (h : ∀ X ∈ P, S.put i k (X x) ∈ Set.range fun A : N => A.val v) (y : H) :
    S.put i k y ∈ closure (Set.range fun A : N => A.val v) := by
  refine closure_mono (Set.range_subset_iff.mpr fun X : P => h X.val X.property)
    (?_ : S.put i k y ∈ closure (Set.range (S.put i k ∘ fun X : P => X.val x)))
  rw [Set.range_comp]
  exact image_closure_subset_closure_image (S.put i k).continuous ⟨y,hP y,rfl⟩

theorem cyclic (h : Regular M ψ Ω) : Cyclic (S.rows M) (S.pair ψ Ω) := by
  refine S.cyclic_of_put fun i k x => ?_
  have hm (X : H →L[ℂ] H) (hX : X ∈ M) : S.put i k (X (if k = 0 then ψ else Ω)) ∈
      Set.range fun A : S.rows M => A.val (S.pair ψ Ω) :=
    ⟨⟨_,S.left_mem hX i k⟩,S.left_pair i k X⟩
  fin_cases k
  · exact S.put_closure h.first (by simpa using hm) x
  · exact S.put_closure h.last (by simpa using hm) x

theorem cyclic' (h : Regular M ψ Ω) : Cyclic (S.rows M).commutant (S.pair ψ Ω) := by
  refine S.cyclic_of_put fun i k x => ?_
  have hm (Y : H →L[ℂ] H) (hY : Y ∈ M.commutant) : S.put i k (Y (if i = 0 then ψ else Ω)) ∈
      Set.range fun A : (S.rows M).commutant => A.val (S.pair ψ Ω) :=
    ⟨⟨_,S.right_mem hY k i⟩,S.right_pair k i Y⟩
  fin_cases i
  · exact S.put_closure h.first' (by simpa using hm) x
  · exact S.put_closure h.last' (by simpa using hm) x

/-- The standard subspace of the pair. -/
def space (h : Regular M ψ Ω) : StandardSubspace K := standard (S.cyclic h) (S.cyclic' h)

end Slot

private def place (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : Fin 2 × Fin 2) : H →L[ℂ] PiLp 2 fun _ : Fin 2 × Fin 2 => H :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 2 × Fin 2 => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin 2 × Fin 2 => H) p

private theorem place_apply (p q : Fin 2 × Fin 2) (x : H) :
    place H p x q = if q = p then x else 0 := by
  change (Pi.single p x : Fin 2 × Fin 2 → H) q = _
  rw [Pi.single_apply]

private theorem place_adjoint (p : Fin 2 × Fin 2) (z : PiLp 2 fun _ : Fin 2 × Fin 2 => H) :
    adjoint (place H p) z = z p := by
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single p]
  · rw [place_apply, ite_eq_left rfl]
  · intro q _ hq
    rw [place_apply, ite_eq_right hq, inner_zero_right]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The four copies realized as one square-summable direct sum. -/
@[no_expose] def slot (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Slot H (PiLp 2 fun _ : Fin 2 × Fin 2 => H) where
  put i k := place H (i,k)
  take_put i k j l x := by
    rw [place_adjoint, place_apply]
    simp only [Prod.mk.injEq]
  total z := by
    ext ⟨i,k⟩
    simp only [place_adjoint, Fin.sum_univ_two, PiLp.add_apply, place_apply]
    fin_cases i <;> fin_cases k <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
