module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Packet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Reordering the two packets and reflecting in their middle plane leaves the scalar reading unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})

def switch (m n : ℕ) : Fin (m+n) ≃ Fin (n+m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

theorem append_swap {m n : ℕ} {α : Type} (a : Fin m → α) (b : Fin n → α) :
    Fin.append a b ∘ switch n m = Fin.append b a := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.comp_apply,Fin.append_left,← finSumFinEquiv_apply_left]
    simp only [switch,Equiv.trans_apply,Equiv.symm_apply_apply]
    change Fin.append a b (finSumFinEquiv (Sum.inr i)) = b i
    rw [finSumFinEquiv_apply_right,Fin.append_right]
  | right i =>
    rw [Function.comp_apply,Fin.append_right,← finSumFinEquiv_apply_right]
    simp only [switch,Equiv.trans_apply,Equiv.symm_apply_apply]
    change Fin.append a b (finSumFinEquiv (Sum.inl i)) = a i
    rw [finSumFinEquiv_apply_left,Fin.append_left]

private def R : Matrix (Fin 3) (Fin 3) ℝ := !![-1,0,0;0,1,0;0,0,1]

private theorem ortho : R.transpose * R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three]

private theorem action (x : Point 2) : R.mulVec x = flip x := by
  funext i
  fin_cases i <;> simp [R,Matrix.mulVec,dotProduct,Fin.sum_univ_three,flip_apply]

include hr hs in
theorem symmetric (hk : Conformal K Δ) (u v : Packet) {t : ℝ} (ht : 0 ≤ t) :
    read K u v t = read K v u t := by
  have he := permute hr hs (Fin.append u.c v.c) (apart u v ht) (switch v.n u.n)
  erw [append_swap u.c v.c,axis,append_swap (flip ∘ u.x) (fun i => v.x i + time t)] at he
  refine he.symm.trans ?_
  let y := Fin.append (fun i => v.x i + time t) (flip ∘ u.x)
  have hy : Function.Injective y := by
    have hi := (apart u v ht).comp (switch v.n u.n).injective
    rwa [axis,append_swap (flip ∘ u.x) (fun i => v.x i + time t)] at hi
  have ht' : (fun i => R.mulVec (y i) + time t) = axis v u t := by
    funext i
    cases i using Fin.addCases with
    | left i => simp only [y,action,axis,Fin.append_left,flip_add,Function.comp_apply]
    | right i => simp only [y,action,axis,Fin.append_right,flip_flip,Function.comp_apply]
  have hh := rigid hk R ortho (time t) (Fin.append v.c u.c) hy
  rw [ht'] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
