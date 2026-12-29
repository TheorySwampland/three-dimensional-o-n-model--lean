module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Grid.Fiber
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! A local lattice box is a chart of the finite torus.
A uniformly bounded number of translates covers the torus. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid

open StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Pressure (box_mem_iff)

theorem chart (L : Side) {r : ℕ} (hr : 1 ≤ r) (h : 32*r ≤ L.val) :
    Set.InjOn (project L) (↑(box (5*r)) : Set Site) := by
  intro x hx y hy he
  funext j
  have hx' := (box_mem_iff x _).mp hx j
  have hy' := (box_mem_iff y _).mp hy j
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x j) (y j) L.val).mp (congrFun he j)
  have hlt : (y j-x j).natAbs < L.val :=
    (show (y j-x j).natAbs ≤ 10*r by omega).trans_lt
      ((Nat.mul_lt_mul_of_pos_right (by decide : 10 < 32) hr).trans_le h)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using hlt))).symm

private theorem cover_aux (L : Side) (r k : ℕ) (hr : 0 < r) (hR : L.val ≤ k*r) :
    ∃ C : Finset (Cube L), C.card ≤ k^3 ∧ ∀ x : Cube L, ∃ c ∈ C,
      ∃ a ∈ box r, c + project L a = x := by
  classical
  let center (q : Fin 3 → Fin k) : Cube L := fun i => (r*(q i).val : ℕ)
  let C := Finset.univ.image center
  refine ⟨C, ?_, ?_⟩
  · calc
      C.card ≤ (Finset.univ : Finset (Fin 3 → Fin k)).card := Finset.card_image_le
      _ = k^3 := by rw [Finset.card_univ,Fintype.card_pi_const,Fintype.card_fin]
  · intro x
    let q (i : Fin 3) : Fin k := ⟨(x i).val/r,
      (Nat.div_lt_iff_lt_mul hr).mpr ((x i).val_lt.trans_le hR)⟩
    let a : Site := fun i => (x i).val % r
    refine ⟨center q,?_,a,?_,?_⟩
    · change center q ∈ Finset.univ.image center
      apply Finset.mem_image.mpr
      exact ⟨q, Finset.mem_univ q, rfl⟩
    · apply (box_mem_iff _ _).mpr
      intro i
      have hi := Nat.mod_lt (x i).val hr
      change -(r:ℤ) ≤ (((x i).val % r:ℕ):ℤ) ∧ (((x i).val % r:ℕ):ℤ) ≤ r
      omega
    · funext i
      change (((r*((x i).val/r):ℕ)):ZMod L.val) + (((x i).val % r:ℕ):ℤ) = x i
      rw [Int.cast_natCast,← Nat.cast_add,Nat.add_comm,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem cover (L : Side) (h : 32 ≤ L.val) :
    ∃ C : Finset (Cube L), C.card ≤ 64^3 ∧ ∀ x : Cube L, ∃ c ∈ C,
      ∃ a ∈ box (L.val/32), c + project L a = x := by
  let r := L.val/32
  have hr : 0 < r := Nat.div_pos h (by decide)
  have hR : L.val ≤ 64*r := by
    have he := Nat.lt_mul_div_succ L.val (by decide : 0 < (32:ℕ))
    change L.val < 32*(r+1) at he
    omega
  exact cover_aux L r 64 hr hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid
end
