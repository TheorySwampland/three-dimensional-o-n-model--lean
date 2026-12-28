module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Select independent rows without dividing the entries. The family
of available rows may be infinite and the coefficient ring only a
domain. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open Matrix

variable {ι β R : Type} [Fintype ι] [CommRing R] [IsDomain R]

theorem select_row (s : Finset ι) (r : β → ι → R)
    (h : ∀ x : ι → R, (∀ i ∉ s, x i = 0) → (∀ b, r b ⬝ᵥ x = 0) → x = 0) :
    ∃ z : s → β, ∀ x : ι → R, (∀ i ∉ s, x i = 0) → (∀ j, r (z j) ⬝ᵥ x = 0) → x = 0 := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨fun j => False.elim (Finset.notMem_empty _ j.property),
      fun _ hx _ => funext fun i => hx i (Finset.notMem_empty _)⟩
  | @insert i s hi ih =>
    have he : ∃ b, r b i ≠ 0 := by
      by_contra! hn
      have hx : (Pi.single i 1 : ι → R) = 0 := by
        refine h _ ?_ (fun b => by rw [dotProduct_single,hn,zero_mul])
        intro j hj
        exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj (Finset.mem_insert_self _ _)) _
      exact one_ne_zero (by simpa using congrFun hx i : (1:R) = 0)
    obtain ⟨b,hb⟩ := he
    let q (a : β) := r b i • r a - r a i • r b
    have hq (x : ι → R) (hx : ∀ j ∉ s, x j = 0) (hh : ∀ a, q a ⬝ᵥ x = 0) : x = 0 := by
      have hy : r b i • x - Pi.single i (r b ⬝ᵥ x) = 0 := by
        apply h
        · intro j hj
          rw [Finset.mem_insert,not_or] at hj
          simp [hx j hj.2,Pi.single_eq_of_ne hj.1]
        intro a
        simpa only [q,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
          dotProduct_single,smul_eq_mul] using hh a
      funext j
      by_cases hji : j = i
      · subst j; exact hx i hi
      have hj := congrFun hy j
      rw [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne hji,sub_zero,Pi.zero_apply,smul_eq_mul] at hj
      exact (mul_eq_zero.mp hj).resolve_left hb
    obtain ⟨u,hu⟩ := ih q hq
    let z (j : (insert i s : Finset ι)) := if hj : j.val ∈ s then u ⟨j,hj⟩ else b
    refine ⟨z,fun x hx hh => ?_⟩
    have hp : r b ⬝ᵥ x = 0 := by
      simpa only [z,dite_eq_right hi] using hh ⟨i,Finset.mem_insert_self i s⟩
    have hr (j : s) : r (u j) ⬝ᵥ x = 0 := by
      simpa only [z,dite_eq_left j.property] using hh ⟨j,Finset.mem_insert_of_mem j.property⟩
    have hy : x - Pi.single i (x i) = 0 := by
      apply hu
      · intro j hj
        by_cases hji : j = i
        · subst j; simp
        simp [Pi.single_eq_of_ne hji,hx j (by simp [hji,hj])]
      intro j
      have h0 : q (u j) i = 0 := by simp [q,mul_comm]
      rw [dotProduct_sub,dotProduct_single,h0,zero_mul,sub_zero]
      unfold q
      rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,hp,hr,smul_zero,smul_zero,sub_zero]
    have he := sub_eq_zero.mp hy
    rw [he,dotProduct_single] at hp
    have hi0 : x i = 0 := (mul_eq_zero.mp hp).resolve_left hb
    rw [he,hi0,Pi.single_zero]

theorem nonsingular_rows [DecidableEq ι] (r : β → ι → R)
    (h : ∀ x : ι → R, (∀ b, r b ⬝ᵥ x = 0) → x = 0) :
    ∃ z : ι → β, (Matrix.of (fun i j => r (z i) j)).det ≠ 0 := by
  obtain ⟨z,hz⟩ := select_row Finset.univ r (fun x _ => h x)
  refine ⟨fun i => z ⟨i,Finset.mem_univ i⟩,fun hd => ?_⟩
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hx (hz x (fun i hi => False.elim (hi (Finset.mem_univ i))) fun j => congrFun he j.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank
