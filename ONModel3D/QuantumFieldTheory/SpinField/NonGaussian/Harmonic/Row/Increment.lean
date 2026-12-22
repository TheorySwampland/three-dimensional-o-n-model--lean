module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Input

/-! The background change is paid by one visit to the inserted index. No factor is iterated through the old background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v x y : Site}
  {P : XY.Charge Site} {V : ι → ι → ℝ} {S T : Finset ι} {i j k : ι}
  {U B : ℝ}
variable {b a : ι → Site}

namespace Controlled
variable (h : Controlled ν b a V U B S) (e : Input ν b a V U B)
    (hk : k ∉ S) (hi : i ≠ k) (hj : j ≠ k)
    (hx : allowed b a S i x) (hy : allowed a b S j y)
include h e hk hi hj hx hy

theorem error :
    leg ν (background b a S) (b k) y * leg ν (background b a S) x (a k) ≤
      (U * factor U B S i * factor U B S j) * (2 * paths V S i k * paths V S k j) *
        leg ν (background b a S) (b k) (a k) * corr ν (background b a S) := by
  have h₁ := h.cross k j hj.symm _ _ (.inl rfl) hy
  have h₂ := h.cross i k hi _ _ hx (.inl rfl)
  rw [show factor U B S k = 1 from ite_eq_right hk,mul_one] at h₁ h₂
  have h₃ := mul_le_mul h₁ h₂ (leg_nonneg e.free ..) ((leg_nonneg e.free ..).trans h₁)
  have he := e.ordinary
  have hp := factor_nonneg e.ordinary e.charge S i
  have hq := factor_nonneg e.ordinary e.charge S j
  have hv := e.small.paths_nonneg S i k
  have hw := e.small.paths_nonneg S k j
  refine h₃.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.half e hk) (by positivity)) h.pos.le))
  ring

theorem move (hij : i ≠ j) :
    leg ν (background b a (insert k S)) x y ≤ U * factor U B S i * factor U B S j *
      (paths V S i j + 2 * paths V S i k * paths V S k j) *
        corr ν (background b a (insert k S)) := by
  have hc := h.cross i j
  rw [background_insert hk]
  apply le_of_mul_le_mul_right _ h.pos
  refine (upper e.free _ _ _ _ _).trans ?_
  have hx' := h.error e hk hi hj hx hy
  rw [mul_add,add_mul,add_mul]
  refine add_le_add ?_ hx'
  rw [mul_right_comm _ (corr ν (_ * _ / _)),mul_comm _ (corr ν (_ * _ / _))]
  exact mul_le_mul_of_nonneg_left (hc hij x y hx hy) (leg_nonneg e.free ..)

end Controlled

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
