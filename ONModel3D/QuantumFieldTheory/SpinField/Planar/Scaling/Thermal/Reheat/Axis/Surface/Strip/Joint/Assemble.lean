module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Relabel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! Three traces of paired open amplitudes under a common relabeling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open _root_.Matrix
open scoped Classical Kronecker

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Joint (Compatible ports mix state state_left state_right)

variable {X Y Z : Type} [Fintype X] [Fintype Y]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

omit [Fintype Y] in
private theorem board_horizontal (n : ℕ) (u : d.SpinTable n) (v : e.SpinTable n)
    (j : Fin 2) (g : d.Cut j → e.Cut j) (W : d.Site → ℝ)
    (hw : ∀ x : d.Site, W x =
      if h : d.side (d.step j x.val) ≠ d.side x.val then
        Strip.Board.Double.bond β n (u x) (v (e.bind j (g ⟨x.val,h⟩)))
      else Strip.Board.Double.bond β n (u x) (u (d.origin (d.step j x.val)))) :
    (∏ x : d.Site, W x) =
      (∏ x, Strip.Board.Double.internal β d n j u x) *
        ∏ x : d.Cut j, if d.side x.val = false then
          Strip.Board.Double.bond β n (u (d.bind j x)) (v (e.bind j (g x))) else 1 := by
  let a (x : d.Cut j) :=
    if d.side x.val = false then Strip.Board.Double.bond β n (u (d.bind j x)) (v (e.bind j (g x))) else 1
  let c (x : X) := if h : d.side (d.step j x) ≠ d.side x then a ⟨x,h⟩ else 1
  have hW : (∏ x : d.Site, W x) =
      ∏ x : X, if hx : d.side x = false then W ⟨x,hx⟩ else 1 := by
    rw [Fintype.prod_dite,Finset.prod_const_one,mul_one]
  have hC : (∏ x : X, c x) = ∏ x : d.Cut j, a x := by
    unfold c
    rw [Fintype.prod_dite,Finset.prod_const_one,mul_one]
  change (∏ x : d.Site, W x) = (∏ x, Strip.Board.Double.internal β d n j u x) * ∏ x, a x
  rw [hW,← hC,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : d.side x = false
  · have horigin : d.origin x = (⟨x,hx⟩ : d.Site) := Subtype.ext (d.origin_left hx)
    rw [dite_eq_left hx,hw]
    by_cases he : d.side (d.step j x) ≠ d.side x
    · have hstep : d.side (d.step j x) ≠ false := fun h => he (h.trans hx.symm)
      simp [hx,hstep,Strip.Board.Double.internal,c,a,Double.bind,horigin]
    · have hstep : d.side (d.step j x) = false := (not_not.mp he).trans hx
      simp [hx,hstep,Strip.Board.Double.internal,c,horigin]
  ·
      simp [hx,Strip.Board.Double.internal,c,a]

theorem assembled_bonds [Fintype Z] (h : Compatible d e f E γ) (n : ℕ)
    (u : d.SpinTable n) (v : e.SpinTable n) (j : Fin 2) :
    (∏ z, Strip.Board.Double.bond β n (state n E (u,v) z) (state n E (u,v) (f j z))) =
      (∏ x, Strip.Board.Double.internal β d n j u x) * (∏ y, Strip.Board.Double.internal β e n j v y) *
        Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind j) (v ∘ e.bind j ∘ γ j) := by
  let s := state n E (u,v)
  let W (x : d.Site) := Strip.Board.Double.bond β n (u x) (s (f j (E (.inl x))))
  let T (y : e.Site) := Strip.Board.Double.bond β n (v y) (s (f j (E (.inr y))))
  have hW := board_horizontal β n u v j (γ j) W (by
    intro x
    dsimp only [W,s]
    rw [h.left]
    split_ifs <;> simp only [state_left,state_right])
  have hT := board_horizontal β n v u j (γ j).symm T (by
    intro y
    dsimp only [T,s]
    rw [h.right]
    split_ifs <;> simp only [state_left,state_right])
  have hcut :
      (∏ x : d.Cut j, if d.side x.val = false then
        Strip.Board.Double.bond β n (u (d.bind j x)) (v (e.bind j (γ j x))) else 1) *
      (∏ y : e.Cut j, if e.side y.val = false then
        Strip.Board.Double.bond β n (v (e.bind j y)) (u (d.bind j ((γ j).symm y))) else 1) =
      Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind j) (v ∘ e.bind j ∘ γ j) := by
    rw [← (γ j).prod_comp (fun y => if e.side y.val = false then
        Strip.Board.Double.bond β n (v (e.bind j y)) (u (d.bind j ((γ j).symm y))) else 1),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [h.side j x,(γ j).symm_apply_apply]
    change _ = Strip.Board.Double.bond β n (u (d.bind j x)) (v (e.bind j (γ j x)))
    cases d.side x.val <;> simp [Strip.Board.Double.bond_comm]
  change (∏ z, Strip.Board.Double.bond β n (s z) (s (f j z))) = _
  rw [← E.prod_comp (fun z => Strip.Board.Double.bond β n (s z) (s (f j z))),Fintype.prod_sum_type]
  change (∏ x : d.Site, Strip.Board.Double.bond β n (s (E (.inl x))) (s (f j (E (.inl x))))) *
      (∏ y : e.Site, Strip.Board.Double.bond β n (s (E (.inr y))) (s (f j (E (.inr y))))) = _
  simp only [s,state_left,state_right]
  change (∏ x, W x) * (∏ y, T y) = _
  rw [hW,hT,mul_mul_mul_comm,hcut]

variable [Fintype Z]

theorem state_vertical (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z)
    (u v : d.SpinTable n × e.SpinTable n) :
    Kernel.vertical (β : ℝ) (Angular.canonical n) u.1 v.1 *
      Kernel.vertical (β : ℝ) (Angular.canonical n) u.2 v.2 =
      Kernel.vertical (β : ℝ) (Angular.canonical n) (state n E u) (state n E v) := by
  unfold Kernel.vertical
  rw [← E.prod_comp (fun z => Kernel.bond (β : ℝ) (Angular.canonical n (state n E u z)) (Angular.canonical n (state n E v z))),
    Fintype.prod_sum_type]
  simp only [state_left,state_right]

theorem horizontal_weight [DecidableEq Z] (h : Compatible d e f E γ) (n : ℕ)
    (u : d.SpinTable n) (v : e.SpinTable n) :
    Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
      (∑ y, Strip.Board.Layer.openLegs β n (d.bind 1) (d.bind 0) u y *
        Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ y)) =
      (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
        (Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) (state n E (u,v)))^2 := by
  rw [openLegs_ports,pow_two,Cycle.half_mul_half,Finset.prod_mul_distrib]
  change _ = (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
    ((∏ z, Strip.Board.Double.bond β n (state n E (u,v) z) (state n E (u,v) (f 0 z))) *
      (∏ z, Strip.Board.Double.bond β n (state n E (u,v) z) (state n E (u,v) (f 1 z))))
  rw [assembled_bonds β h n u v 0,assembled_bonds β h n u v 1,Strip.Board.Double.weight,Strip.Board.Double.weight]
  have hcard := Fintype.card_congr (state n E)
  rw [Fintype.card_prod] at hcard
  rw [← hcard,Nat.cast_mul,_root_.mul_inv_rev]
  ring

theorem assembled_trace [DecidableEq Z] (h : Compatible d e f E γ) (n : ℕ) (L : ℕ+) :
    ((mix (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ))^L.val).trace =
      Periodic.Z β n L (f 0) (f 1) :=
  Joint.layer_trace β n L d e γ (state n E) (f 0) (f 1) (state_vertical β n E) (horizontal_weight β h n)

open Planar.Recovery.Plane.Pressure.Thermal.Joint
  (openMat rowEquiv colEquiv openMat_relabel trace_openMat mix_isHermitian trace_cross_relabel)

variable [DecidableEq Z]

set_option synthInstance.maxSize 1024

theorem trace_open (h : Compatible d e f E γ)
    (n L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
    let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
    (openMat (Strip.Board.Double.layer β d n) L g *
      ((openMat (Strip.Board.Double.layer β e n) L g).submatrix (rowEquiv L u) (colEquiv L g u v))ᵀ).trace =
        Periodic.Z β n t (f 0) (f 1) := by
  dsimp only
  rw [← openMat_relabel]
  change (openMat (Strip.Board.Double.layer β d n) L g * (openMat (Strip.Board.Double.layer β e n ∘ ports n γ) L g)ᵀ).trace = _
  have hB (x : d.Ports n 1 × d.Ports n 0) : ((Strip.Board.Double.layer β e n ∘ ports n γ) x).IsHermitian :=
    Strip.Board.Double.layer_hermitian β e n (ports n γ x)
  calc
    _ = ((mix (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ))^(2*L+2*g)).trace :=
      trace_openMat (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ) L g
        (mix_isHermitian (Strip.Board.Double.layer_hermitian β d n) hB)
    _ = _ := by rw [← ht]; exact assembled_trace β h n t

set_option maxHeartbeats 800000 in
theorem trace_labels {I : Type} [Fintype I]
    (h : Compatible d e f E γ) (n L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g)
    (i : I ≃ (Fin L → d.Ports n 1)) (o : I ≃ (Fin L → e.Ports n 1))
    (hio : (i.prodCongr i).trans (rowEquiv L ((γ 1).arrowCongr (Equiv.refl (Angular.Bits n)))) =
      o.prodCongr o) :
    let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
    let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
    let A := (openMat (Strip.Board.Double.layer β d n) L g).submatrix (i.prodCongr i) (Equiv.refl _)
    let B := (openMat (Strip.Board.Double.layer β e n) L g).submatrix (o.prodCongr o) (colEquiv L g u v)
    (A*Aᵀ).trace = Periodic.Z β n t (d.step 0) (d.step 1) ∧
      (B*Bᵀ).trace = Periodic.Z β n t (e.step 0) (e.step 1) ∧
      (A*Bᵀ).trace = Periodic.Z β n t (f 0) (f 1) := by
  intro u v A B
  refine ⟨?_,?_,?_⟩
  · dsimp only [A]
    rw [trace_cross_relabel]
    exact Strip.Board.Double.trace_active β d n L g t ht
  · dsimp only [B]
    rw [trace_cross_relabel]
    exact Strip.Board.Double.trace_active β e n L g t ht
  · let C := (openMat (Strip.Board.Double.layer β e n) L g).submatrix (rowEquiv L u) (colEquiv L g u v)
    have hB : B = C.submatrix (i.prodCongr i) (Equiv.refl _) := by
      ext m a
      exact congrArg (fun y => openMat (Strip.Board.Double.layer β e n) L g y (colEquiv L g u v a))
        (Equiv.congr_fun hio m).symm
    rw [hB]
    dsimp only [A]
    exact (trace_cross_relabel (i.prodCongr i) (Equiv.refl _) (openMat (Strip.Board.Double.layer β d n) L g) C).trans
      (trace_open β h n L g t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint
end
