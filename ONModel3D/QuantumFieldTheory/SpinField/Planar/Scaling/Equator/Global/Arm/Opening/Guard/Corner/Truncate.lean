module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Bound
import Mathlib.Tactic.Positivity

/-! The second moment of a conditional covariance from its first and eighth
moments. The level of truncation is free. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Window.Bridge (Channel)

variable {I E K : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K]

theorem square_cut {t H : ℝ} (ht : 0 ≤ t) (hh : 0 < H) : t^2 ≤ H * t + t^8 / H^6 := by
  rcases le_total t H with h|h
  · exact (sq t).trans_le ((mul_le_mul_of_nonneg_right h ht).trans
      (le_add_of_nonneg_right (by positivity)))
  have hp := pow_le_pow_left₀ hh.le h 6
  have hi : t^2 ≤ t^8 / H^6 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hp (sq_nonneg t)).trans_eq (by ring)
  exact hi.trans (le_add_of_nonneg_left (mul_nonneg hh.le ht))

theorem second_cut (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (i j : Fin 2) (a b : I) {H : ℝ} (hh : 0 < H) :
    A.moment g S i j a b 2 ≤ H * A.moment g S i j a b 1 + A.moment g S i j a b 8 / H^6 := by
  have hf : Bounded (fun z : (I → Spin 2) × (K → ℝ) => A.cov g S z.1 z.2 i j a b) :=
    ⟨(A.cov_cont g S i j a b).measurable,2,fun _ => A.cov_bound g S _ _ i j a b⟩
  have h₁ := (hf.abs.pow 1).integrable (A.joint g S).toMeasure
  have h₂ := (hf.abs.pow 2).integrable (A.joint g S).toMeasure
  have h₈ := (hf.abs.pow 8).integrable (A.joint g S).toMeasure
  rw [A.moment_joint,A.moment_joint,A.moment_joint,← integral_const_mul,← integral_div,
    ← integral_add (h₁.const_mul H) (h₈.div_const _)]
  refine integral_mono h₂ ((h₁.const_mul H).add (h₈.div_const _)) fun z => ?_
  have h := square_cut (abs_nonneg (A.cov g S z.1 z.2 i j a b)) hh
  simpa only [pow_one] using h

/-- The first moment is at most the two-point function of the free state. -/
theorem first_cut (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (i j : Fin 2) (a b : I) {M : ℝ} (hm : NonGaussian.Bridge.response g 1 a b ≤ M) :
    A.moment g S i j a b 1 ≤ M := by
  have h := A.first g S i j a b
  have hb := Channel.fraction_bounds g S a b hm
  have hf := Channel.fraction_mass g S a b hm
  have hp := (NonGaussian.Bridge.response_nonneg g 1 a b).trans hm
  have hi := mul_le_of_le_one_right hp hb.2
  have hn : 0 ≤ A.moment g S i j a b 1 := by
    rw [A.moment_joint]
    exact integral_nonneg fun _ => by positivity
  rw [← hf] at h
  linarith only [h,hi,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner
