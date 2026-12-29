module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Bond
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-! # Grouped transfer rows and their exact reflection factors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


variable {I : Type*} {K : Matrix I I ℝ} {k : ℕ}

def inside (K : Matrix I I ℝ) (x : Fin (k+1) → I) : ℝ :=
  ∏ i : Fin k, K (x i.castSucc) (x i.succ)

theorem inside_rev (hK : K.PosSemidef) (x : Fin (k+1) → I) :
    inside K (x ∘ Fin.rev) = inside K x := by
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ,Fin.revPerm_apply]
  have h := congrFun (congrFun hK.isHermitian.eq (x i.rev.castSucc)) (x i.rev.succ)
  simpa only [Matrix.conjTranspose_apply,star_trivial] using h

variable [Fintype I] [DecidableEq I]

/-- Cut a periodic transfer between two consecutive layers. The open
bond is represented by the same real Gram factor on both sides. -/
def column (hK : K.PosSemidef) (k : ℕ) : Chain (Fin (k+1) → I) I where
  left a x := (Kernel.real_gram_factor hK).choose a (x 0)
  right x b := ((inside K x * (Kernel.real_gram_factor hK).choose b (x (Fin.last k)) : ℝ) : ℂ)
  reverse := Fin.revPerm.arrowCongr (Equiv.refl I)
  reflect x a b := by
    let G := (Kernel.real_gram_factor hK).choose
    change (G a ((x ∘ Fin.rev) 0) : ℂ) *
        ((inside K (x ∘ Fin.rev) * G b ((x ∘ Fin.rev) (Fin.last k)) : ℝ) : ℂ) =
      star ((G b (x 0) : ℂ) * ((inside K x * G a (x (Fin.last k)) : ℝ) : ℂ))
    rw [inside_rev hK, Function.comp_apply, Function.comp_apply, Fin.rev_zero, Fin.rev_last]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal,Complex.ofReal_mul]
    ring

theorem column_reverse (hK : K.PosSemidef) (x : Fin (k+1) → I) :
    (column hK k).reverse x = x ∘ Fin.rev := rfl

theorem column_glue (hK : K.PosSemidef) (x y : Fin (k+1) → I) :
    (column hK k).glue x y = ((inside K x * K (x (Fin.last k)) (y 0) : ℝ) : ℂ) := by
  let G := (Kernel.real_gram_factor hK).choose
  have hsum : K (x (Fin.last k)) (y 0) = ∑ a, G a (x (Fin.last k)) * G a (y 0) := by
    have h := congrFun (congrFun (Kernel.real_gram_factor hK).choose_spec
      (x (Fin.last k))) (y 0)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] using h
  change (∑ a, ((inside K x * G a (x (Fin.last k)) : ℝ) : ℂ) * G a (y 0)) = _
  rw [hsum, Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← Complex.ofReal_mul, mul_assoc]

variable {m : ℕ} [NeZero m]

def cells (m k : ℕ) [NeZero m] [NeZero k] :
    (ZMod (m*k) → I) ≃ (ZMod m → Fin k → I) :=
  ((cell m k).symm.arrowCongr (Equiv.refl I)).trans (Equiv.curry _ _ _)

omit [Fintype I] [DecidableEq I] in
theorem cells_apply (x : ZMod (m*(k+1)) → I) (a : ZMod m) (i : Fin (k+1)) :
    cells m (k+1) x a i = x (cell m (k+1) (a,i)) := rfl

theorem cell_glue (hK : K.PosSemidef) (x : ZMod (m*(k+1)) → I) (a : ZMod m) :
    (column hK k).glue (cells m (k+1) x a) (cells m (k+1) x (a+1)) =
      ∏ i : Fin (k+1), (K (x (cell m (k+1) (a,i))) (x (cell m (k+1) (a,i)+1)) : ℂ) := by
  rw [column_glue, inside,Complex.ofReal_mul,Complex.ofReal_prod, Fin.prod_univ_castSucc]
  have hlast := cell_wrap m (k+1) a (Fin.last k) rfl
  rw [hlast]
  apply congrArg (fun z : ℂ => z * (K (x (cell m (k+1) (a, Fin.last k)))
    (x (cell m (k+1) (a+1,0))) : ℂ))
  apply Finset.prod_congr rfl
  intro i _
  have hi : (i.castSucc : Fin (k+1)).val + 1 < k+1 := Nat.succ_lt_succ i.isLt
  rw [cell_step m (k+1) a i.castSucc hi]
  rfl

theorem column_partition (hK : K.PosSemidef) (F : ZMod m → (Fin (k+1) → I) → ℂ) :
    (column hK k).partition F = ∑ x : ZMod (m*(k+1)) → I,
      (∏ t, (K (x t) (x (t+1)) : ℂ)) * ∏ a, F a (cells m (k+1) x a) := by
  symm
  refine Fintype.sum_equiv (cells m (k+1)) _ _ fun x => ?_
  simp only [Finset.prod_mul_distrib]
  rw [← (cell m (k+1)).prod_comp (fun t => (K (x t) (x (t+1)) : ℂ)),
    Fintype.prod_prod_type]
  simp only [cell_glue]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
