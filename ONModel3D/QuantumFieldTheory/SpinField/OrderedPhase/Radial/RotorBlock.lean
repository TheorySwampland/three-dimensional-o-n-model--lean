module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorAssociation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The conditional angular block of embedding/association/longitudinal.md,
lines 33–38 and continuity/small.md, lines 68–70 and 87–92. A field term
has a single evaluation charge, while a bond has the ratio of two charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.AxialComparison (BlockPartition)
open scoped unitInterval

variable {V E : Type} (x y : E → V)

def rotorCharge : E ⊕ V → XY.Charge V :=
  Sum.elim (fun e => XY.evaluation (x e) / XY.evaluation (y e)) XY.evaluation

variable [Fintype E]

private theorem continuous_rotor_weight (q : E → XY.Charge V) :
    Continuous (fun p : (E → ℝ) × (V → Circle) => XY.angleWeight q p.1 1 p.2) :=
  (continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp continuous_fst).mul
      ((XY.realTest (q e) 1).continuous.comp continuous_snd)).rexp

variable [Fintype V]

theorem continuous_rotor_partition (q : E → XY.Charge V) :
    Continuous (fun A => XY.partition q A 1) := by
  unfold XY.partition
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.product V)
      (f := fun A z => XY.angleWeight q A 1 z) (continuous_rotor_weight q) isCompact_univ

theorem continuous_rotorExpectation (q : E → XY.Charge V) (p : XY.Charge V) :
    Continuous (fun A => rotorExpectation q A p) := by
  refine Continuous.div ?_ (continuous_rotor_partition q) fun A => (XY.partition_pos q A 1).ne'
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.product V)
      (f := fun A z => XY.realTest p 1 z * XY.angleWeight q A 1 z)
      (((XY.realTest p 1).continuous.comp continuous_snd).mul (continuous_rotor_weight q))
      isCompact_univ

def rotorZ (J : E → ℝ) (h : V → ℝ) (u : V → I) : ℝ :=
  XY.partition (rotorCharge x y) (strength x y J h u) 1

def rotorMean (J : E → ℝ) (h : V → ℝ) (p : XY.Charge V) (u : V → I) : ℝ :=
  rotorExpectation (rotorCharge x y) (strength x y J h u) p

theorem continuous_rotorMean (J : E → ℝ) (h : V → ℝ) (p : XY.Charge V) :
    Continuous (rotorMean x y J h p) :=
  (continuous_rotorExpectation (rotorCharge x y) p).comp (continuous_strength x y J h)

theorem rotorMean_le_one (J : E → ℝ) (h : V → ℝ) (p : XY.Charge V) (u : V → I) :
    rotorMean x y J h p u ≤ 1 :=
  rotorExpectation_le_one _ _ _

variable {J : E → ℝ} {h : V → ℝ}

theorem rotor_block (hJ : 0 ≤ J) (hh : 0 ≤ h) : BlockPartition (rotorZ x y J h) :=
  blockPartition_of_strength x y hJ hh (continuous_rotor_partition (rotorCharge x y))
    (fun A => XY.partition_pos _ A 1) (rotor_partition_lattice (rotorCharge x y))

theorem rotorMean_nonneg (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : XY.Charge V) (u : V → I) :
    0 ≤ rotorMean x y J h p u :=
  rotorExpectation_nonneg _ (strength_nonneg x y hJ hh u) p

theorem rotorMean_mem (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : XY.Charge V) (u : V → I) :
    rotorMean x y J h p u ∈ Set.Icc 0 1 :=
  ⟨rotorMean_nonneg x y hJ hh p u, rotorMean_le_one x y J h p u⟩

theorem monotone_rotorMean (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : XY.Charge V) :
    Monotone (rotorMean x y J h p) :=
  fun u _ huv => rotorExpectation_mono _ (strength_nonneg x y hJ hh u)
    (monotone_strength x y hJ hh huv) p

theorem rotorMean_association (hJ : 0 ≤ J) (hh : 0 ≤ h) (p r : XY.Charge V) (u : V → I) :
    rotorMean x y J h p u * rotorMean x y J h r u ≤
      XY.angleAverage (rotorCharge x y) (strength x y J h u) 1
        (fun z => XY.realTest p 1 z * XY.realTest r 1 z) :=
  rotor_association _ (strength_nonneg x y hJ hh u) p r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
