module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign

/-! Symmetry of smooth real derivatives. First interchange the two outer
derivatives of an arbitrary fixed contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}


theorem peel (h : ContDiff ℝ ∞ f) (x : E) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) x (v 0) := by
  exact (h.differentiable_iteratedFDeriv (m := n) (by
    exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) x).iteratedFDeriv_succ_apply_left'

theorem outer (h : ContDiff ℝ ∞ f) (x : E) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x v =
      fderiv ℝ (fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail v)))) x
        (v 0) (v (Fin.succ 0)) := by
  let A := fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail v))
  have ha : ContDiff ℝ ∞ A :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
      (Fin.tail (Fin.tail v))).contDiff.comp (h.iteratedFDeriv_right (by simp))
  rw [peel h]
  simp_rw [peel h _ (Fin.tail v)]
  have hd : ContDiff ℝ ∞ (fderiv ℝ A) := ha.fderiv_right (by simp)
  rw [fderiv_clm_apply (hd.differentiable (by simp) x)
    (differentiableAt_const (Fin.tail v 0))]
  simp [A,Fin.tail]

theorem adjacent (h : ContDiff ℝ ∞ f) (x : E) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x (v ∘ swap 0 (Fin.succ 0)) =
      iteratedFDeriv ℝ (n+2) f x v := by
  have ht : Fin.tail (Fin.tail (v ∘ swap 0 (Fin.succ 0))) = Fin.tail (Fin.tail v) := by
    funext i
    change v (swap 0 (Fin.succ 0) i.succ.succ) = v i.succ.succ
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun he => Fin.succ_ne_zero i (Fin.succ_injective _ he))]
  have ha : ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail v))) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
      (Fin.tail (Fin.tail v))).contDiff.comp (h.iteratedFDeriv_right (by simp))
  rw [outer h,outer h,ht,Function.comp_apply,Function.comp_apply,
    swap_apply_left,swap_apply_right]
  exact (ha.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
