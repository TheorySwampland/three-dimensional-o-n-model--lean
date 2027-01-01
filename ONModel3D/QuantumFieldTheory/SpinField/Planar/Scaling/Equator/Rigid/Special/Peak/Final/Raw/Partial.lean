module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import QFTInfra.Foundation.Spacetime
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp

/-! Constant directional differentiation commutes with the remaining
iterated derivative. Record the formula with the last slot explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz

open QFTInfra.Foundation (Point)
open scoped ContDiff

variable {x : Point 2} {f g : Point 2 → ℝ} {j n : ℕ}
    {ι : Type*} {S : Finset ι} {U V : ι → Point 2 → ℝ}

def partialAt (f : Point 2 → ℝ) (v : Point 2) (x : Point 2) :=
  fderiv ℝ f x v

theorem partial_smooth (hf : ContDiff ℝ ∞ f) (v : Point 2) :
    ContDiff ℝ ∞ (partialAt f v) := by
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hf).2

theorem partial_last (hf : ContDiff ℝ ∞ f) (x v : Point 2) (W : Fin j → Point 2) :
    iteratedFDeriv ℝ j (partialAt f v) x W =
      iteratedFDeriv ℝ (j+1) f x (Fin.snoc W v) := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have he := ev.iteratedFDeriv_comp_left (x := x) hd.contDiffAt (i := j) (by simp)
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  exact congrArg (fun T => T W) he

theorem partial_first (hf : ContDiff ℝ ∞ f) (x : Point 2) (W : Fin (n+1) → Point 2) :
    iteratedFDeriv ℝ (n+1) f x W =
      iteratedFDeriv ℝ n (partialAt f (W (Fin.last n))) x (Fin.init W) := by
  rw [partial_last hf,Fin.snoc_init_self]

theorem partial_sum (h : ∀ i ∈ S, ContDiff ℝ ∞ (U i)) (v : Point 2) :
    partialAt (fun x => ∑ i ∈ S, U i x) v =
      (fun x => ∑ i ∈ S, partialAt (U i) v x) := by
  funext x
  unfold partialAt
  rw [fderiv_fun_sum (A := U) (fun i hi =>
    (contDiff_infty_iff_fderiv.mp (h i hi)).1 x),_root_.sum_apply]

theorem partial_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : Point 2) :
    partialAt (fun y => f y * g y) v x =
      f x * partialAt g v x + g x * partialAt f v x := by
  unfold partialAt
  rw [fderiv_fun_mul ((contDiff_infty_iff_fderiv.mp hf).1 x)
    ((contDiff_infty_iff_fderiv.mp hg).1 x)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz
end
