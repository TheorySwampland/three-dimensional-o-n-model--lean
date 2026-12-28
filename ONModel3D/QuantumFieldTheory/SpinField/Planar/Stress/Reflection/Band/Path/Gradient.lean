module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Sum
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Chain rule for the finite graph partition with a specified set of successful pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

def gradient (g : Network V E) (J : E → ℝ) (p : List (V × V)) (v : E → ℝ) :=
  ∑ e, g.partialSum J p e (slope (J e)) * v e

theorem partition_deriv (g : Network V E) (p : List (V × V))
    {J : ℝ → E → ℝ} {v : E → ℝ} {r : ℝ}
    (h : ∀ e, HasDerivAt (fun t => J t e) (v e) r) :
    HasDerivAt (fun t => g.partition (J t) p) (g.gradient (J r) p v) r := by
  have hb (w : E → Bool) (e : E) (_ : e ∈ Finset.univ) :
      HasDerivAt (fun t => edge (J t e) (w e)) (slope (J r e) (w e) * v e) r := by
    have hd := (derivative_edge (J r e) (w e)).comp r (h e)
    simpa only [Function.comp_def] using! hd
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun w (_ : w ∈ Finset.univ) =>
    (HasDerivAt.fun_finsetProd (hb w)).mul_const (g.number w p)
  simp only [smul_eq_mul, Finset.sum_mul] at he
  rw [Finset.sum_comm] at he
  unfold gradient partialSum
  simp only [Finset.sum_mul]
  convert he using 1
  · rfl
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun w _ => ?_
  unfold without
  ring

theorem continuous_slope (b : Bool) : Continuous (fun r => slope r b) := by
  cases b <;> simp [slope] <;> fun_prop

theorem continuous_gradient (g : Network V E) (p : List (V × V)) (v : E → ℝ) :
    Continuous (fun J => g.gradient J p v) :=
  continuous_finsetSum _ fun e _ =>
    (continuous_finsetSum _ fun w _ =>
      ((continuous_finsetProd _ fun f _ =>
        (continuous_edge (w f)).comp (continuous_apply f)).mul
          ((continuous_slope (w e)).comp (continuous_apply e))).mul
            continuous_const).mul continuous_const

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
