module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Definition

/-! Group the sixteen active indices by the four physical apertures.
The two y faces of the single aperture are listed in the opposite
order from the within-row reflection sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Thermal.Pillow (alternate four)
open Balance.Optimize (D E F G copies twice)
open _root_.Matrix
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

namespace Single

open Balance.Heat.Board.Pillow (pick)

variable {I : Type}

def collect (x : Bool → Bool → E I) (f : E I → I) : E I :=
  ((f (x false false),f (x false true)),(f (x true false),f (x true true)))

def unpack (I : Type) : G I ≃ (Bool → Bool → E I) where
  toFun x r t := ((pick x.1 true r t,pick x.1 false r t),
    (pick x.2 true r t,pick x.2 false r t))
  invFun x := ((collect x (·.1.2),collect x (·.1.1)),(collect x (·.2.2),collect x (·.2.1)))
  left_inv _ := rfl
  right_inv x := by
    funext r t
    cases r <;> cases t <;> rfl

theorem unpack_copies (h : Matrix I I ℝ) (x y : G I) :
    copies h x y =
      ∏ r, ∏ t, twice (twice h) (unpack I x r t) (unpack I y r t) := by
  simp only [copies,twice,Fintype.prod_bool,kroneckerMap_apply]
  simp only [unpack,Equiv.coe_fn_mk,pick,ite_true,Bool.false_eq_true,ite_false]
  ac_rfl

private def pairs (I : Type) : G I × G I ≃ (Bool → Bool → E I × E I) where
  toFun p r t := (unpack I p.1 r t,unpack I p.2 r t)
  invFun p := ((unpack I).symm (fun r t => (p r t).1),(unpack I).symm (fun r t => (p r t).2))
  left_inv p := Prod.ext ((unpack I).symm_apply_apply p.1) ((unpack I).symm_apply_apply p.2)
  right_inv p := by
    funext r t
    dsimp only
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

private theorem power_sum {X : Type} [Fintype X] (f : X → ℝ) :
    (∑ x : Bool → Bool → X, ∏ r, ∏ t, f (x r t)) = (∑ z, f z)^4 := by
  calc
    _ = ∏ _r : Bool, ∏ _t : Bool, ∑ z, f z := by
      simp only [Fintype.prod_sum]
    _ = _ := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_bool,← pow_mul]

private theorem trace_pair {X : Type} [Fintype X] (P Q : Matrix X X ℝ) :
    (P*Q).trace = ∑ p : X × X, P p.1 p.2 * Q p.2 p.1 := by
  rw [Fintype.sum_prod_type]
  simp only [trace,diag_apply,Matrix.mul_apply]

theorem fourth [Fintype I] (P : Matrix (G I) (G I) ℝ) (Q : Matrix (E I) (E I) ℝ)
    (hP : ∀ x y, P x y = ∏ r, ∏ t, Q (unpack I x r t) (unpack I y r t))
    (h : Matrix I I ℝ) :
    Balance.Optimize.price P h = ((Q * twice (twice h)).trace)^4 := by
  let f (z : E I × E I) := Q z.1 z.2 * twice (twice h) z.2 z.1
  calc
    _ = ∑ p : G I × G I, P p.1 p.2 * copies h p.2 p.1 :=
      trace_pair P (copies h)
    _ = ∑ a : Bool → Bool → E I × E I, ∏ r, ∏ t, f (a r t) := by
      refine Fintype.sum_equiv (pairs I) _ _ fun p => ?_
      simp only [hP,unpack_copies,f,pairs,Equiv.coe_fn_mk,Finset.prod_mul_distrib]
    _ = (∑ z, f z)^4 := power_sum f
    _ = _ := congrArg (· ^ 4) (trace_pair Q (twice (twice h))).symm

end Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
