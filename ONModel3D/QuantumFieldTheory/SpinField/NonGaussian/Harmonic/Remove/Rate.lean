module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Change

/-! The three possible receivers cost one quarter, one quarter and two times the corresponding walk entry. The same constants work for every label count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

theorem price_light (hU : 0 < U) :
    singleRate U * singleRate U * U = 1/4 := by
  unfold singleRate
  field_simp
  rw [Real.sq_sqrt hU.le]
  ring

theorem price_single (hU : 0 < U) (hB : 0 < B) :
    doubleRate U B * singleRate U * B = 1/4 := by
  unfold doubleRate singleRate
  field_simp
  norm_num

theorem price_double (hU : 0 < U) (hB : 0 < B) :
    doubleRate U B * doubleRate U B * (B*(B/U)) = 1/4 := by
  unfold doubleRate
  field_simp
  rw [Real.sq_sqrt hU.le]
  ring

theorem price_tip (hU : 0 < U) (hB : 0 < B) :
    doubleRate U B * (2*Real.sqrt U) * (2*(B/U)) = 2 := by
  unfold doubleRate
  field_simp
  rw [Real.sq_sqrt hU.le]

theorem price {L A P Q κ w : ℝ} (h : L ≤ c*d*A) (he : P ≤ B*w*Q)
    (hp : c*d*B = κ) (hn : 0 ≤ P) (hl : 0 ≤ L) :
    L*P ≤ κ*w*(A*Q) := by
  refine (mul_le_mul h he hn (hl.trans h)).trans_eq ?_
  rw [← hp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
