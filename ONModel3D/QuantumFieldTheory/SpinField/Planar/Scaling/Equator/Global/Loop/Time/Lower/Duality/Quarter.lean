module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Walk
import Mathlib.Data.List.OfFn

/-! Reverse and concatenate the four physical time paths in a squared trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix

namespace Quarter

variable {J S : Type} [Fintype J] [DecidableEq J]
    (D : S → Matrix J J ℂ) {l : ℕ}

/-- Product of the successive bonds and the intervening slice factors. -/
def run (w : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) : Matrix J J ℂ :=
  (List.ofFn fun i : Fin l => V i.castSucc * D (w i)).prod * V (Fin.last l)

theorem first (w : Fin (l+1) → S) (V : Fin (l+1+1) → Matrix J J ℂ) :
    run D w V = V 0 * D (w 0) * run D (fun i => w i.succ) (fun i => V i.succ) := by
  simp only [run,List.ofFn_succ,List.prod_cons, mul_assoc]
  rfl

theorem last (w : Fin (l+1) → S) (V : Fin (l+1+1) → Matrix J J ℂ) :
    run D w V = run D (fun i => w i.castSucc) (fun i => V i.castSucc) *
      D (w (Fin.last l)) * V (Fin.last (l+1)) := by
  simp only [run,List.ofFn_succ_last,List.prod_append,List.prod_cons,List.prod_nil,
    Matrix.mul_one,mul_assoc]

theorem turn (hD : ∀ x, (D x)ᵀ = D x)
    (w : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) :
    (run D w V)ᵀ = run D (fun i => w i.rev) (fun i => (V i.rev)ᵀ) := by
  induction l with
  | zero =>
    simp only [run,List.ofFn_zero,List.prod_nil,Matrix.one_mul]
    rfl
  | succ l ih =>
    rw [last,transpose_mul,transpose_mul,hD,ih,first]
    simp only [Fin.rev_zero,Fin.rev_succ,mul_assoc]

theorem bar (hD : ∀ x, (D x).map (starRingEnd ℂ) = D x)
    (w : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) :
    (run D w V).map (starRingEnd ℂ) =
      run D w (fun i => (V i).map (starRingEnd ℂ)) := by
  induction l with
  | zero => simp only [run,List.ofFn_zero,List.prod_nil,Matrix.one_mul]
  | succ l ih =>
    rw [first,Matrix.map_mul,Matrix.map_mul,hD,ih,first]

/-- Move the complete endpoint weight to the start of this quarter. -/
theorem carry (c : S) (w : Fin l → S) (V : Fin (l+1) → Matrix J J ℂ) :
    D c * run D w V = (List.ofFn fun i : Fin (l+1) => D ((Fin.cons c w : Fin (l+1) → S) i) * V i).prod := by
  induction l generalizing c with
  | zero =>
    simp only [run,List.ofFn_zero,List.prod_nil,Matrix.one_mul,List.ofFn_succ,
      List.prod_cons,Fin.cons_zero,Matrix.mul_one]
    rfl
  | succ l ih =>
    rw [first,List.ofFn_succ,List.prod_cons,Fin.cons_zero]
    have htail : (Fin.cons (w 0) (fun i => w i.succ) : Fin (l+1) → S) = w := by
      funext i
      cases i using Fin.cases <;> rfl
    have h := ih (w 0) (fun i => w i.succ) (fun i => V i.succ)
    rw [htail] at h
    simp only [Fin.cons_succ,mul_assoc]
    rw [h]

end Quarter

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
