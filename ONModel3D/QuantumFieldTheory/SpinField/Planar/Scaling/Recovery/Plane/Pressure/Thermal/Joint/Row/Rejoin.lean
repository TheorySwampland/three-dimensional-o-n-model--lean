module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Joined.Definition
import Mathlib.Tactic.Ring

/-! Close the unused spatial legs and retain the same open matrix under
an equivalent labeling of the assembled sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix Finset
open scoped Classical

variable {Z Z' K O P : Type}

def splitFaces (n : ℕ) (τ : K ⊕ O ≃ P) :
    ((O → Angular.Bits n) × (K → Angular.Bits n)) ≃ (P → Angular.Bits n) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (τ.arrowCongr (Equiv.refl _)))

private theorem split_legs [Fintype K] [Fintype O] [Fintype P] (n : ℕ) (τ : K ⊕ O ≃ P)
    (x : P → Angular.Bits n) (o : O → Angular.Bits n) (k : K → Angular.Bits n) :
    Layer.legs n x (splitFaces n τ (o,k)) =
      Layer.legs n (x ∘ τ ∘ Sum.inl) k * Layer.legs n (x ∘ τ ∘ Sum.inr) o := by
  unfold Layer.legs
  rw [← τ.prod_comp (fun p => Layer.gram n (x p) (splitFaces n τ (o,k) p)),Fintype.prod_sum_type]
  simp only [splitFaces,Equiv.trans_apply,Equiv.prodComm_apply,Equiv.arrowCongr_apply,
    Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply]
  rfl

private theorem split_vertical [Fintype K] [Fintype O] [Fintype P] (n : ℕ) (τ : K ⊕ O ≃ P)
    (x y : P → Angular.Bits n) :
    Kernel.vertical betaChi (Angular.canonical n) x y =
      Kernel.vertical betaChi (Angular.canonical n) (x ∘ τ ∘ Sum.inl) (y ∘ τ ∘ Sum.inl) *
      Kernel.vertical betaChi (Angular.canonical n) (x ∘ τ ∘ Sum.inr) (y ∘ τ ∘ Sum.inr) := by
  unfold Kernel.vertical
  rw [← τ.prod_comp (fun p => Kernel.bond betaChi (Angular.canonical n (x p))
    (Angular.canonical n (y p))),Fintype.prod_sum_type]
  rfl

theorem rejoin [Fintype Z] [Fintype K] [Fintype O] [Fintype P] (n : ℕ) (τ : K ⊕ O ≃ P)
    (f : Fin 2 → Z → Z) (L R : P → Z) (k k' : K → Angular.Bits n) :
    opened n f (L ∘ τ ∘ Sum.inl) (R ∘ τ ∘ Sum.inl) (k,k') =
      ∑ o : O → Angular.Bits n, opened n f L R (splitFaces n τ (o,k),splitFaces n τ (o,k')) := by
  classical
  ext i j
  simp only [opened,Matrix.of_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [split_vertical n τ]
  simp only [split_legs n τ]
  let L₀ := x ∘ L ∘ τ ∘ Sum.inl
  let R₀ := x ∘ R ∘ τ ∘ Sum.inl
  let L₁ := x ∘ L ∘ τ ∘ Sum.inr
  let R₁ := x ∘ R ∘ τ ∘ Sum.inr
  let s := Kernel.vertical betaChi (Angular.canonical n) L₀ R₀
  let t := Kernel.vertical betaChi (Angular.canonical n) L₁ R₁
  let c := (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
    (Kernel.half betaChi (Angular.canonical n) (f 0) (f 1) x)^2
  let a := Layer.legs n L₀ k
  let b := Layer.legs n R₀ k'
  let v := Layer.legs n x i
  let w := Layer.legs n x j
  change c / s * (a * b) * v * w =
    ∑ o : O → Angular.Bits n, c / (s*t) * ((a * Layer.legs n L₁ o) * (b * Layer.legs n R₁ o)) * v * w
  have ht : 0 < t := Finset.prod_pos (fun _ _ => Real.exp_pos _)
  have ht' : (∑ o : O → Angular.Bits n, Layer.legs n L₁ o * Layer.legs n R₁ o) = t :=
    Layer.legs_eq n L₁ R₁
  symm
  calc
    _ = (c / (s*t) * (a*b) * v * w) *
        (∑ o : O → Angular.Bits n, Layer.legs n L₁ o * Layer.legs n R₁ o) := by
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
    opened n f L R p = (opened n g (e ∘ L) (e ∘ R) p).submatrix E E := by
  classical
  let E := e.arrowCongr (Equiv.refl (Angular.Bits n))
  have he (x : Z → Angular.Bits n) (z : Z) : E x (e z) = x z := by
    change x (e.symm (e z)) = x z
    rw [e.symm_apply_apply]
  have hcomp (x : Z → Angular.Bits n) (r : K → Z) : E x ∘ (e ∘ r) = x ∘ r :=
    funext fun k => he x (r k)
  have hh (x : Z → Angular.Bits n) :
      Kernel.half betaChi (Angular.canonical n) (g 0) (g 1) (E x) =
      Kernel.half betaChi (Angular.canonical n) (f 0) (f 1) x := by
    unfold Kernel.half
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [← h 0 z,← h 1 z,he,he,he]
  have hlegs (x y : Z → Angular.Bits n) : Layer.legs n (E x) (E y) = Layer.legs n x y := by
    unfold Layer.legs
    rw [← e.prod_comp]
    simp only [he]
  have hcard := Fintype.card_congr E
  change opened n f L R p = (opened n g (e ∘ L) (e ∘ R) p).submatrix E E
  ext i j
  simp only [opened,Matrix.of_apply,Matrix.submatrix_apply]
  conv_rhs => rw [← E.sum_comp]
  simp only [hh,hcomp,hlegs,← hcard]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
