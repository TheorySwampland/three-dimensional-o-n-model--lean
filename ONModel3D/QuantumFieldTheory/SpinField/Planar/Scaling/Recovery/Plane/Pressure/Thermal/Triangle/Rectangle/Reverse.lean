module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Basic
import Mathlib.Tactic.Ring

/-! Reflecting the first axis exchanges its two boundary wires and reverses
the order on both wires of the perpendicular axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open scoped Classical

variable {C : Type}

private theorem through_succ {n q : ℕ} (B : C → C → ℝ) (Q : Fin (n+1) → Fin q → C) :
    (∏ i, ∏ j, if i.val+1 < n+1 then B (Q i j) (Q (i+1) j) else 1) =
      ∏ i : Fin n, ∏ j, B (Q i.castSucc j) (Q i.succ j) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : ¬(Fin.last n).val+1 < n+1 := by simp
  simp only [ite_eq_right hlast,Finset.prod_const_one,mul_one]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have hi : i.castSucc.val+1 < n+1 := by have := i.isLt; simp only [Fin.val_castSucc]; omega
  have hnext : i.castSucc+1 = i.succ :=
    Fin.ext ((Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)).trans (Fin.val_succ i).symm)
  rw [ite_eq_left hi,hnext]

private theorem through_reverse (p q : ℕ+) (B : C → C → ℝ)
    (hB : ∀ a b, B a b = B b a) (Q : RectField p q C) :
    rectThrough p q B (fun i j => Q i.rev j) = rectThrough p q B Q := by
  obtain ⟨p,hp⟩ := p
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ n =>
    calc
      _ = ∏ i : Fin n, ∏ j, B (Q i.castSucc.rev j) (Q i.succ.rev j) :=
        through_succ B (fun i j => Q i.rev j)
      _ = (∏ i : Fin n, ∏ j, B (Q i.castSucc j) (Q i.succ j)) := by
        rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin n => ∏ j, B (Q i.castSucc j) (Q i.succ j))]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        rw [Fin.rev_castSucc,Fin.rev_succ]
        exact hB _ _
      _ = _ := (through_succ B Q).symm

theorem rect_reverse [Fintype C] (p q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hB : ∀ a b, B a b = B b a) (x y : Wire q C) (t u : Wire p C) :
    rect p q V B E x y t u = rect p q V B E y x (t ∘ Fin.rev) (u ∘ Fin.rev) := by
  let e : Equiv.Perm (RectField p q C) :=
    ⟨fun Q i j => Q i.rev j,fun Q i j => Q i.rev j,
      fun Q => funext fun i => by simp only [Fin.rev_rev],
      fun Q => funext fun i => by simp only [Fin.rev_rev]⟩
  have hzero : (0 : Fin p.val).rev = deep p := by
    apply Fin.ext
    simp [deep,Fin.val_rev]
  have hdeep : (deep p).rev = (0 : Fin p.val) := by rw [← hzero,Fin.rev_rev]
  unfold rect
  congr 1
  refine Fintype.sum_equiv e _ _ fun Q => ?_
  have hV := Equiv.prod_comp (Fin.revPerm (n := p.val)) (fun i => ∏ j, V (Q i j))
  have hE₀ := Equiv.prod_comp (Fin.revPerm (n := p.val)) (fun i => E (Q i 0) (t i))
  have hE₁ := Equiv.prod_comp (Fin.revPerm (n := p.val)) (fun i => E (Q i (deep q)) (u i))
  have hT : rectThrough q p B (fun j i => Q i.rev j) = rectThrough q p B (fun j i => Q i j) := by
    unfold rectThrough
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Equiv.prod_comp (Fin.revPerm (n := p.val))
      (fun i => if j.val+1 < q.val then B (Q i j) (Q i (j+1)) else 1)
  simp only [rectWeight,rectBulk,Function.comp_apply,e,Equiv.coe_fn_mk,hzero,hdeep]
  rw [through_reverse p q B hB,hT]
  change _ = (∏ i, ∏ j, V (Q (Fin.revPerm i) j)) * _ * _ * _ * _ *
    (∏ i, E (Q (Fin.revPerm i) 0) (t (Fin.revPerm i))) *
    (∏ i, E (Q (Fin.revPerm i) (deep q)) (u (Fin.revPerm i)))
  rw [hV,hE₀,hE₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
