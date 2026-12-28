module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring

/-! Separation by traces of a finite family of evaluations in a domain.
The evaluations need not be distinct and no field extension structure
is required on the source. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

variable {R S κ : Type} [CommRing R] [CommRing S] [IsDomain S] [CharZero S] [Fintype κ]

theorem trace_separates (A : κ → R →+* S) {x : R}
    (h : ∀ y, (∑ i, A i (x*y)) = 0) (k : κ) : A k x = 0 := by
  classical
  have ht (s : Finset S) (y : R) :
      (∑ i, (∏ z ∈ s, (A i x - z)) * A i (x*y)) = 0 := by
    induction s using Finset.induction_on generalizing y with
    | empty => simpa using h y
    | @insert z s hz ih =>
      have he := congrArg₂ (· - ·) (ih (x*y)) (congrArg (z * ·) (ih y))
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,mul_zero,sub_zero] at he
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
      rw [Finset.prod_insert hz,map_mul (A i) x (x*y)]
      ring
  let s := (Finset.univ.image fun i => A i x).erase (A k x)
  let t := Finset.univ.filter fun i => A i x = A k x
  have hv : (∑ i, (∏ z ∈ s, (A i x - z)) * A i (x*1)) =
      ∑ _i ∈ t, (∏ z ∈ s, (A k x - z)) * A k x := by
    unfold t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_one]
    by_cases he : A i x = A k x
    · rw [ite_eq_left he,he]
    have hi : A i x ∈ s := Finset.mem_erase.mpr
      ⟨he,Finset.mem_image_of_mem (fun j => A j x) (Finset.mem_univ i)⟩
    rw [ite_eq_right he,Finset.prod_eq_zero hi (sub_self _),zero_mul]
  have hp : (∏ z ∈ s, (A k x - z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hz => sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm
  have hc : (t.card : S) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr (show t.Nonempty from ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)).ne'
  rw [ht,Finset.sum_const,nsmul_eq_mul] at hv
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left hc)).resolve_left hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
