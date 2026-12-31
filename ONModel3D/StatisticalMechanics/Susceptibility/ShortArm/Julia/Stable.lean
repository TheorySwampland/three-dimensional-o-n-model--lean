module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Exponential

/-! The logarithmic derivative in a closed cone direction has the
required sign on the entire open tube. The Möbius curve stays in that
tube whenever its two generating directions are in the open cone. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia

open MvPolynomial LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (scale_causal)

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {d : ℕ}
    {P : MvPolynomial (Axis I N) ℝ} {u v w : Axis I N → ℝ}

theorem sign (hh : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (hw : w ∈ causal I a) {y : Axis I N → ℂ} (hy : (fun i => (y i).im) ∈ future I a) :
    (complexEval y (dir w P) / complexEval y P).im ≤ 0 := by
  have hn : complexEval y P ≠ 0 := nonzero_tube hh (hp _ hy) y fun _ => rfl
  have he : (complexLine P y w).eval 0 = complexEval y P := by
    simp only [eval_complexLine, zero_mul, add_zero, complexEval]
  have hd : (complexLine P y w).derivative.eval 0 = complexEval y (dir w P) := by
    simp only [derivative_complexLine, eval_complexLine, zero_mul, add_zero, complexEval]
  rw [← he, ← hd]
  refine logDeriv_im_nonpos _ (fun s hs => ?_) (he ▸ hn)
  rw [eval_complexLine]
  refine nonzero_tube hh (hp _ (causal_add_future (scale_causal hw hs.le) hy)) _ fun i => ?_
  simp [add_comm]

omit [Fintype I] in
theorem curve_mem (x : Axis I N → ℝ) (hu : u ∈ future I a) (hv : v ∈ future I a)
    {z : ℂ} (hz : 0 < z.im) :
    (fun i => (curve x u v z i).im) ∈ future I a := by
  have he : (fun i => (curve x u v z i).im) = z.im • u + (bend z).im • v := by
    funext i
    simp [curve]
  rw [he]
  exact future_add (future_smul hu hz) (future_smul hv (bend_pos hz))

theorem holomorphic (hh : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (x w : Axis I N → ℝ) (hu : u ∈ future I a) (hv : v ∈ future I a)
    (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (ratio P x w u v) z := by
  have hn : complexEval (curve x u v z) P ≠ 0 :=
    nonzero_tube hh (hp _ (curve_mem x hu hv hz)) _ fun _ => rfl
  have hd (Q : MvPolynomial (Axis I N) ℝ) := eval_diff Q (curve_diff x u v hz)
  exact ((hd (dir w P)).div (hd P) hn).neg

theorem upper (hh : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (x : Axis I N → ℝ) (hu : u ∈ future I a) (hv : v ∈ future I a)
    (hw : w ∈ causal I a) (z : ℂ) (hz : 0 < z.im) : 0 ≤ (ratio P x w u v z).im := by
  rw [ratio, Complex.neg_im]
  exact neg_nonneg.mpr (sign hh hp hw (curve_mem x hu hv hz))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia
