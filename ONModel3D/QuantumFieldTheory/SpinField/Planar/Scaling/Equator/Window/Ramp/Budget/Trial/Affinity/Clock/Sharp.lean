module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A multiplicative comparison of nonnegative tests on a good
pair of records pays the square of its error in the signed score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

variable {A B U V : Finset Site} {F G : Pair} {μ : Spatial.Law}
    {u : BondState A} {v : BondState B} {ε : ℝ}

theorem Witness.separate_line (h : Witness U V F G) (he : 0 ≤ ε)
    (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    (1+ε)*separate μ u v (high F) - max (1-ε) 0 * separate μ u v (low F) +
      separate μ u v G ≤ ε^2 * separate μ u v (fun _ _ => 1) := by
  have hi := (high_test h.slope).continuous
  have hj := (low_test h.slope).continuous
  have hp := (int_point μ u v hi).const_mul (1+ε)
  have hq := (int_point μ u v hj).const_mul (max (1-ε) 0)
  have hr := int_point μ u v h.intercept.continuous
  have hs := (int_point μ u v (F := fun _ _ => 1) continuous_const).const_mul (ε^2)
  rw [separate_point μ u v hi,separate_point μ u v hj,
    separate_point μ u v h.intercept.continuous,
    separate_point μ u v (F := fun _ _ => 1) continuous_const,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub hp hq,← integral_add (hp.sub' hq) hr]
  refine integral_mono ((hp.sub' hq).add hr) hs fun p => ?_
  have hm := mul_le_mul_of_nonneg_left (h.line he p.1 p.2)
    (mul_nonneg (kernel_nonneg u p.1) (kernel_nonneg v p.2))
  dsimp only [point]
  linarith only [hm]

theorem Witness.sharp (h : Witness U V F G) (he : 0 ≤ ε)
    (hc : ∀ H : Pair, Test U V H → (∀ σ τ, 0 ≤ H σ τ) →
      |coupled μ u v H - separate μ u v H| ≤ ε * separate μ u v H) :
    coupled μ u v F + separate μ u v G ≤ ε^2 * (Band.weight μ u * Band.weight μ v) := by
  have hp := (abs_le.mp (hc _ (high_test h.slope) (fun _ _ => le_max_right ..))).2
  have hq := (abs_le.mp (hc _ (low_test h.slope) (fun _ _ => le_max_right ..))).1
  have hl : max (1-ε) 0 * separate μ u v (low F) ≤ coupled μ u v (low F) := by
    rcases le_total 0 (1-ε) with ht|ht
    · rw [max_eq_left ht]
      linarith only [hq]
    rw [max_eq_right ht,zero_mul]
    exact integral_nonneg fun σ => mul_nonneg
      (mul_nonneg (kernel_nonneg ..) (kernel_nonneg ..)) (le_max_right ..)
  rw [split_slope h.slope,← separate_one]
  linarith only [hl,hp,h.separate_line he μ u v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
