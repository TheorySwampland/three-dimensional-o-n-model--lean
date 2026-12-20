module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder
import Mathlib.Tactic.Linarith

/-! The angular block in embedding/association/rank.md, lines 96–100,
longitudinal.md, lines 33–38 and continuity/small.md, lines 68–70.
The charge family permits both bonds and fixed-direction fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.AxialComparison (vary partition_lattice)

variable {V E : Type} [Fintype V] [Fintype E] (q : E → XY.Charge V)
    {L A B U : E → ℝ}

def rotorExpectation (A : E → ℝ) (p : XY.Charge V) : ℝ :=
  XY.angleAverage q A 1 (XY.realTest p 1)

theorem rotorExpectation_nonneg (hA : 0 ≤ A) (p : XY.Charge V) :
    0 ≤ rotorExpectation q A p := by
  have h := XY.comparison q (A := A) (B := A) hA (fun _ => le_rfl) 1 p (-1)
  have he (z) : XY.realTest p (-1) z = -XY.realTest p 1 z := by
    simp [XY.realTest, XY.re, Circle.coe_neg]
  simp only [XY.angleAverage, he, neg_mul, integral_neg, neg_div] at h
  unfold rotorExpectation XY.angleAverage
  linarith only [h]

theorem rotorExpectation_le_one (A : E → ℝ) (p : XY.Charge V) :
    rotorExpectation q A p ≤ 1 := by
  have hc := XY.continuous_angleWeight q A 1
  have hi : Integrable (fun z => XY.realTest p 1 z * XY.angleWeight q A 1 z) (XY.product V) :=
    ((XY.realTest p 1).continuous.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (div_le_one (XY.partition_pos q A 1)).mpr
    (integral_mono hi (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) fun z => ?_)
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe (p z * 1))

theorem rotorExpectation_mono (hA : 0 ≤ A) (hAB : A ≤ B) (p : XY.Charge V) :
    rotorExpectation q A p ≤ rotorExpectation q B p :=
  XY.comparison q hA hAB 1 p 1

theorem rotor_log_partition_deriv (A d : E → ℝ) (s : ℝ) :
    HasDerivAt (fun t => Real.log (XY.partition q (vary A d t) 1))
      (∑ e, d e * rotorExpectation q (vary A d s) (q e)) s := by
  have he (t) : XY.decrease A (-d) t = vary A d t := by
    funext e
    simp only [XY.decrease, vary, Pi.neg_apply, mul_neg, sub_neg_eq_add]
  simpa only [he, Pi.neg_apply, Pi.one_apply, neg_mul, Finset.sum_neg_distrib, neg_neg,
    rotorExpectation] using XY.log_partition_deriv q A (-d) 1 s

theorem rotor_partition_lattice (hl : 0 ≤ L) (ha : L ≤ A) (hb : L ≤ B)
    (hu : A - L ≤ U - B) :
    XY.partition q A 1 * XY.partition q B 1 ≤ XY.partition q L 1 * XY.partition q U 1 :=
  partition_lattice (fun A => XY.partition q A 1) (fun A e => rotorExpectation q A (q e))
    (fun A => XY.partition_pos q A 1) (fun _ hA e => rotorExpectation_nonneg q hA (q e))
    (fun _ _ hA hAB e => rotorExpectation_mono q hA hAB (q e))
    (rotor_log_partition_deriv q) hl ha hb hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
