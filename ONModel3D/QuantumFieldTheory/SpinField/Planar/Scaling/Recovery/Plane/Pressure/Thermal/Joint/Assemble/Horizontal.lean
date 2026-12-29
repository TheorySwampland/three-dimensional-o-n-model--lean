module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble.Definition

/-! In each direction of a compatible assembly, the bonds split into the
internal bonds of the two boards and exactly one bond per paired cut. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical BigOperators

variable {X Y Z : Type} [Fintype X] [Fintype Y]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

omit [Fintype Y] in
private theorem board_horizontal (n : ℕ) (u : d.SpinTable n) (v : e.SpinTable n)
    (j : Fin 2) (g : d.Cut j → e.Cut j) (W : d.Site → ℝ)
    (hw : ∀ x : d.Site, W x =
      if h : d.side (d.step j x.val) ≠ d.side x.val then
        Double.bond n (u x) (v (e.bind j (g ⟨x.val,h⟩)))
      else Double.bond n (u x) (u (d.origin (d.step j x.val)))) :
    (∏ x : d.Site, W x) =
      (∏ x, d.internal n j u x) *
        ∏ x : d.Cut j, if d.side x.val = false then
          Double.bond n (u (d.bind j x)) (v (e.bind j (g x))) else 1 := by
  let a (x : d.Cut j) :=
    if d.side x.val = false then Double.bond n (u (d.bind j x)) (v (e.bind j (g x))) else 1
  let c (x : X) := if h : d.side (d.step j x) ≠ d.side x then a ⟨x,h⟩ else 1
  have hW : (∏ x : d.Site, W x) =
      ∏ x : X, if hx : d.side x = false then W ⟨x,hx⟩ else 1 := by
    rw [Fintype.prod_dite,Finset.prod_const_one,mul_one]
  have hC : (∏ x : X, c x) = ∏ x : d.Cut j, a x := by
    unfold c
    rw [Fintype.prod_dite,Finset.prod_const_one,mul_one]
  change (∏ x : d.Site, W x) = (∏ x, d.internal n j u x) * ∏ x, a x
  rw [hW,← hC,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : d.side x = false
  · have horigin : d.origin x = (⟨x,hx⟩ : d.Site) := Subtype.ext (d.origin_left hx)
    rw [dite_eq_left hx,hw]
    by_cases he : d.side (d.step j x) ≠ d.side x
    · have hstep : d.side (d.step j x) ≠ false := fun h => he (h.trans hx.symm)
      simp [hx,hstep,Double.internal,c,a,Double.bind,horigin]
    · have hstep : d.side (d.step j x) = false := (not_not.mp he).trans hx
      simp [hx,hstep,Double.internal,c,horigin]
  ·
      simp [hx,Double.internal,c,a]

theorem Compatible.horizontal [Fintype Z] (h : Compatible d e f E γ) (n : ℕ)
    (u : d.SpinTable n) (v : e.SpinTable n) (j : Fin 2) :
    (∏ z, Double.bond n (state n E (u,v) z) (state n E (u,v) (f j z))) =
      (∏ x, d.internal n j u x) * (∏ y, e.internal n j v y) *
        Kernel.vertical betaChi (Angular.canonical n) (u ∘ d.bind j) (v ∘ e.bind j ∘ γ j) := by
  let s := state n E (u,v)
  let W (x : d.Site) := Double.bond n (u x) (s (f j (E (.inl x))))
  let T (y : e.Site) := Double.bond n (v y) (s (f j (E (.inr y))))
  have hW := board_horizontal n u v j (γ j) W (by
    intro x
    dsimp only [W,s]
    rw [h.left]
    split_ifs <;> simp only [state_left,state_right])
  have hT := board_horizontal n v u j (γ j).symm T (by
    intro y
    dsimp only [T,s]
    rw [h.right]
    split_ifs <;> simp only [state_left,state_right])
  have hcut :
      (∏ x : d.Cut j, if d.side x.val = false then
        Double.bond n (u (d.bind j x)) (v (e.bind j (γ j x))) else 1) *
      (∏ y : e.Cut j, if e.side y.val = false then
        Double.bond n (v (e.bind j y)) (u (d.bind j ((γ j).symm y))) else 1) =
      Kernel.vertical betaChi (Angular.canonical n) (u ∘ d.bind j) (v ∘ e.bind j ∘ γ j) := by
    rw [← (γ j).prod_comp (fun y => if e.side y.val = false then
        Double.bond n (v (e.bind j y)) (u (d.bind j ((γ j).symm y))) else 1),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [h.side j x,(γ j).symm_apply_apply]
    change _ = Double.bond n (u (d.bind j x)) (v (e.bind j (γ j x)))
    cases d.side x.val <;> simp [Double.bond_comm]
  change (∏ z, Double.bond n (s z) (s (f j z))) = _
  rw [← E.prod_comp (fun z => Double.bond n (s z) (s (f j z))),Fintype.prod_sum_type]
  change (∏ x : d.Site, Double.bond n (s (E (.inl x))) (s (f j (E (.inl x))))) *
      (∏ y : e.Site, Double.bond n (s (E (.inr y))) (s (f j (E (.inr y))))) = _
  simp only [s,state_left,state_right]
  change (∏ x, W x) * (∏ y, T y) = _
  rw [hW,hT,mul_mul_mul_comm,hcut]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
