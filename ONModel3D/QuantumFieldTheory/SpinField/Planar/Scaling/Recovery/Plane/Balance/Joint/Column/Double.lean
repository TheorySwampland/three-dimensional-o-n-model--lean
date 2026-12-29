module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Crossing

/-! Two independently expanded columns can be read in any common order of their open faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


open Heat.Board.Time (interval)

variable {U K X I : Type} [Fintype U] [Fintype K] [Fintype X] [Fintype I]
    [DecidableEq I]

def pairLayer (A : X → Matrix I I ℝ) (e : U × K ≃ X × X)
    (y : U × K) : Matrix (D I) (D I) ℝ :=
  A (e y).1 ⊗ₖ A (e y).2

omit [Fintype U] [Fintype K] [Fintype X] in
theorem pair_interval (A : X → Matrix I I ℝ) (e : U × K ≃ X × X)
    (L : ℕ) (p : Fin L → U × K) :
    interval (pairLayer A e) L p =
      interval A L (fun t => (e (p t)).1) ⊗ₖ interval A L (fun t => (e (p t)).2) := by
  induction L with
  | zero => simp only [interval,List.ofFn_zero,List.prod_nil,one_kronecker_one]
  | succ L ih =>
    have h := ih (fun t => p t.succ)
    unfold interval at h ⊢
    simp only [List.ofFn_succ,List.prod_cons]
    rw [h,pairLayer,mul_kronecker_mul]

def wordEquiv (e : U × K ≃ X × X) (L : ℕ) :
    (Fin L → K) × (Fin L → U) ≃ (Fin L → X) × (Fin L → X) :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => U) (fun _ => K)).symm.trans <|
      ((Equiv.refl (Fin L)).arrowCongr e).trans
        (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => X) (fun _ => X))

theorem Rank.pair {A : X → Matrix I I ℝ} {L : ℕ} {b : ℝ}
    (ha : Rank (interval A L) b) (e : U × K ≃ X × X) :
    Rank (onWord (pairLayer A e) L) (b*b) := by
  have h := (ha.tensor ha).relabel (wordEquiv e L) (Equiv.refl (D I))
  have he : onWord (pairLayer A e) L = fun p =>
      (interval A L (wordEquiv e L p).1 ⊗ₖ interval A L (wordEquiv e L p).2).submatrix
        (Equiv.refl (D I)) (Equiv.refl (D I)) := by
    funext p
    exact pair_interval A e L (fun t => (p.2 t,p.1 t))
  rw [he]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
