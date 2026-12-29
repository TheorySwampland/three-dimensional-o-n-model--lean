module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Dilation

/-! Mixed derivatives in the projective parameter and in logarithmic frequency. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable def jet (q : ℝ) (g : ℝ → ℝ) (i j : ℕ) (a s : ℝ) : ℂ :=
  iteratedDeriv j (fun t => transform
    (fun y => iteratedDeriv i (fun u => squeeze q u g y) a) (Real.exp t)) s

theorem jet_zero (q : ℝ) (g : ℝ → ℝ) (a s : ℝ) :
    jet q g 0 0 a s = transform (squeeze q a g) (Real.exp s) := by
  simp only [jet,iteratedDeriv_zero]

theorem jet_zero_left (q : ℝ) (g : ℝ → ℝ) (j : ℕ) (a s : ℝ) :
    jet q g 0 j a s =
      iteratedDeriv j (fun t => transform (squeeze q a g) (Real.exp t)) s := by
  simp only [jet,iteratedDeriv_zero]

theorem jet_zero_right (q : ℝ) (g : ℝ → ℝ) (i : ℕ) (a s : ℝ) :
    jet q g i 0 a s =
      transform (fun y => iteratedDeriv i (fun u => squeeze q u g y) a) (Real.exp s) := by
  simp only [jet,iteratedDeriv_zero]

theorem jet_step (q : ℝ) (g : ℝ → ℝ) (i j : ℕ) (a : ℝ) :
    jet q g i (j+1) a = deriv (jet q g i j a) := by
  funext s
  rw [jet,iteratedDeriv_succ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
