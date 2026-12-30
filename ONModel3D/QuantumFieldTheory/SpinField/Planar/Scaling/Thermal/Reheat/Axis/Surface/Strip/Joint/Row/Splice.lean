module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Exchange
import Mathlib.Tactic.Ring

/-! Close the unused seams and apply the reciprocal test at each thermal parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance (reflected)
open Planar.Recovery.Plane.Balance.Heat.Board.Time (interval active)
open Planar.Recovery.Plane.Balance.Joint.Column (crossLayer pairLayer reciprocal Rank)

section

variable {Z Z' K O P : Type}

private theorem split_legs [Fintype K] [Fintype O] [Fintype P] (n : ℕ) (τ : K ⊕ O ≃ P)
    (x : P → Angular.Bits n) (o : O → Angular.Bits n) (k : K → Angular.Bits n) :
    Strip.Board.Layer.legs β n x (splitFaces n τ (o,k)) =
      Strip.Board.Layer.legs β n (x ∘ τ ∘ Sum.inl) k * Strip.Board.Layer.legs β n (x ∘ τ ∘ Sum.inr) o := by
  unfold Strip.Board.Layer.legs
  rw [← τ.prod_comp (fun p => Strip.Board.Layer.gram β n (x p) (splitFaces n τ (o,k) p)),Fintype.prod_sum_type]
  simp only [splitFaces,Equiv.trans_apply,Equiv.prodComm_apply,Equiv.arrowCongr_apply,
    Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply]
  rfl

private theorem split_vertical [Fintype K] [Fintype O] [Fintype P] (n : ℕ) (τ : K ⊕ O ≃ P)
    (x y : P → Angular.Bits n) :
    Kernel.vertical (β : ℝ) (Angular.canonical n) x y =
      Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ τ ∘ Sum.inl) (y ∘ τ ∘ Sum.inl) *
      Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ τ ∘ Sum.inr) (y ∘ τ ∘ Sum.inr) := by
  unfold Kernel.vertical
  rw [← τ.prod_comp (fun p => Kernel.bond (β : ℝ) (Angular.canonical n (x p))
    (Angular.canonical n (y p))),Fintype.prod_sum_type]
  rfl

theorem rejoin [Fintype Z] [Fintype K] [Fintype O] [Fintype P] (n : ℕ) (τ : K ⊕ O ≃ P)
    (f : Fin 2 → Z → Z) (L R : P → Z) (k k' : K → Angular.Bits n) :
    opened β n f (L ∘ τ ∘ Sum.inl) (R ∘ τ ∘ Sum.inl) (k,k') =
      ∑ o : O → Angular.Bits n, opened β n f L R (splitFaces n τ (o,k),splitFaces n τ (o,k')) := by
  classical
  ext i j
  simp only [opened,Matrix.of_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [split_vertical β n τ]
  simp only [split_legs β n τ]
  let L₀ := x ∘ L ∘ τ ∘ Sum.inl
  let R₀ := x ∘ R ∘ τ ∘ Sum.inl
  let L₁ := x ∘ L ∘ τ ∘ Sum.inr
  let R₁ := x ∘ R ∘ τ ∘ Sum.inr
  let s := Kernel.vertical (β : ℝ) (Angular.canonical n) L₀ R₀
  let t := Kernel.vertical (β : ℝ) (Angular.canonical n) L₁ R₁
  let c := (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
    (Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) x)^2
  let a := Strip.Board.Layer.legs β n L₀ k
  let b := Strip.Board.Layer.legs β n R₀ k'
  let v := Strip.Board.Layer.legs β n x i
  let w := Strip.Board.Layer.legs β n x j
  change c / s * (a * b) * v * w =
    ∑ o : O → Angular.Bits n, c / (s*t) * ((a * Strip.Board.Layer.legs β n L₁ o) * (b * Strip.Board.Layer.legs β n R₁ o)) * v * w
  have ht : 0 < t := Finset.prod_pos (fun _ _ => Real.exp_pos _)
  have ht' : (∑ o : O → Angular.Bits n, Strip.Board.Layer.legs β n L₁ o * Strip.Board.Layer.legs β n R₁ o) = t :=
    Strip.Board.Layer.legs_eq β n L₁ R₁
  symm
  calc
    _ = (c / (s*t) * (a*b) * v * w) *
        (∑ o : O → Angular.Bits n, Strip.Board.Layer.legs β n L₁ o * Strip.Board.Layer.legs β n R₁ o) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    _ = _ := by
      rw [ht',div_mul_eq_div_div]
      rw [mul_right_comm (c / s / t * (a*b) * v) w t,
        mul_right_comm (c / s / t * (a*b)) v t,
        mul_right_comm (c / s / t) (a*b) t,div_mul_cancel₀ _ ht.ne']

theorem opened_relabel [Fintype Z] [Fintype Z'] [Fintype K] (n : ℕ) (e : Z ≃ Z')
    (f : Fin 2 → Z → Z) (g : Fin 2 → Z' → Z') (L R : K → Z)
    (p : (K → Angular.Bits n) × (K → Angular.Bits n)) (h : ∀ j x, e (f j x) = g j (e x)) :
    let E := e.arrowCongr (Equiv.refl (Angular.Bits n))
    opened β n f L R p = (opened β n g (e ∘ L) (e ∘ R) p).submatrix E E := by
  classical
  let E := e.arrowCongr (Equiv.refl (Angular.Bits n))
  have he (x : Z → Angular.Bits n) (z : Z) : E x (e z) = x z := by
    change x (e.symm (e z)) = x z
    rw [e.symm_apply_apply]
  have hcomp (x : Z → Angular.Bits n) (r : K → Z) : E x ∘ (e ∘ r) = x ∘ r :=
    funext fun k => he x (r k)
  have hh (x : Z → Angular.Bits n) :
      Kernel.half (β : ℝ) (Angular.canonical n) (g 0) (g 1) (E x) =
      Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) x := by
    unfold Kernel.half
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [← h 0 z,← h 1 z,he,he,he]
  have hlegs (x y : Z → Angular.Bits n) : Strip.Board.Layer.legs β n (E x) (E y) = Strip.Board.Layer.legs β n x y := by
    unfold Strip.Board.Layer.legs
    rw [← e.prod_comp]
    simp only [he]
  have hcard := Fintype.card_congr E
  change opened β n f L R p = (opened β n g (e ∘ L) (e ∘ R) p).submatrix E E
  ext i j
  simp only [opened,Matrix.of_apply,Matrix.submatrix_apply]
  conv_rhs => rw [← E.sum_comp]
  simp only [hh,hcomp,hlegs,← hcard]

end

section

variable {K O : Type} [Fintype K] [Fintype O]
    (n : ℕ) (d a y : ℕ+) (τ : K ⊕ O ≃ Rim y)

theorem splice (p : (K → Angular.Bits n) × (K → Angular.Bits n)) :
    opened β n (fun j x => x + ![(1,0),(0,1)] j)
      (left d a y ∘ pin d y ∘ τ ∘ Sum.inl)
      (right d a y ∘ pin a y ∘ mate y ∘ τ ∘ Sum.inl) p =
      (crossLayer (pairLayer (Strip.Column.Layer.layer β n d y) (leftFaces n y τ))
        (pairLayer (Strip.Column.Layer.layer β n a y) (rightFaces n y τ)) p).submatrix
          (pack n d a y) (pack n d a y) := by
  refine (rejoin β n τ (fun j x => x + ![(1,0),(0,1)] j)
    (left d a y ∘ pin d y) (right d a y ∘ pin a y ∘ mate y) p.1 p.2).trans ?_
  ext i j
  simp only [crossLayer,submatrix_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun o _ => ?_
  exact congrArg (fun M => M i j) (full β n d a y (splitFaces n τ) (o,p.1) (o,p.2))

end

variable {K U I J : Type} [Fintype K] [Fintype U] [Fintype I] [Fintype J]
    [DecidableEq K] [DecidableEq U] [DecidableEq I] [DecidableEq J]
    (n : ℕ) (d a y : ℕ+) (A : U × (K → Angular.Bits n) → Matrix I I ℝ)
    (B : U × (K → Angular.Bits n) → Matrix J J ℝ)

def Matched : Prop :=
  ∃ (O : Type) (_ : Fintype O) (τ : K ⊕ O ≃ Rim y)
    (σ : I × J ≃ (World d a y → Angular.Bits n)),
    ∀ p, crossLayer A B p =
      (opened β n (fun j x => x + ![(1,0),(0,1)] j) (left d a y ∘ pin d y ∘ τ ∘ Sum.inl)
        (right d a y ∘ pin a y ∘ mate y ∘ τ ∘ Sum.inl) p).submatrix σ σ

theorem test (h : Matched β n d a y A B)
    (hA : (reflected A).PosSemidef) (hB : (reflected B).PosSemidef)
    (L k r : ℕ) {u v w : ℝ}
    (hu : Rank (interval (Strip.Column.Layer.layer β n d y) L) u)
    (hv : Rank (interval (Strip.Column.Layer.layer β n a y) L) v)
    (hc : ∃ c : ℝ, 4 * ((reflected A)^k).trace^2 * ((reflected B)^k).trace^2 *
      ((u*u)*(v*v)) < c ∧ ‖reflected A‖^r * ‖reflected B‖^r * c^2 ≤ w) :
    ∃ W : Matrix (Fin L → U) (Fin L → U) ℝ, W.PosDef ∧
      Real.sqrt ((active A L (4*k+r) * (W ⊗ₖ W)).trace *
        (active B L (4*k+r) * (W ⊗ₖ W)⁻¹).trace) ≤ w := by
  obtain ⟨O,f,τ,σ,hσ⟩ := h
  let e := σ.trans (pack n d a y)
  let C := pairLayer (Strip.Column.Layer.layer β n d y) (leftFaces n y τ)
  let D := pairLayer (Strip.Column.Layer.layer β n a y) (rightFaces n y τ)
  have he (p) : crossLayer A B p = (crossLayer C D p).submatrix e e :=
    (hσ p).trans (congrArg (fun M => M.submatrix σ σ) (splice β n d a y τ p))
  obtain ⟨c,hc,hcost⟩ := hc
  obtain ⟨J,hJ,hbound⟩ :=
    reciprocal e A B C D L he (hu.pair (leftFaces n y τ)) (hv.pair (rightFaces n y τ))
      hA hB k r hc
  exact ⟨J,hJ,hbound.trans hcost⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
