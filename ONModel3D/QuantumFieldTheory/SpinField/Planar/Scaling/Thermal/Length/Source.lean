module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row

/-! Linearization of the single-root inequality on the actual free
graphs of the temperature band. The field can be arbitrarily small.
The denominator used by the field comparison is the susceptibility
density of its own row. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity)

variable {β K : ℝ} {N L i : ℕ}

def Single (hb : 0 ≤ β) (K : ℝ) (N L i : ℕ) : Prop :=
  let G := freeGraph hb (box N)
  ∀ q z, Linear.Clear q z (L*2^i) → ∀ a b : ↥(box N),
    ¬ cube z (L*2^i) a → ¬ cube z (L*2^i) b →
      Probe G q a b (cube z (2^i)) (cube z (3*2^i))
        (boxDensity (XY.freeState β) (2^i)) (K * Linear.mean hb q a z (3*2^i))

theorem Single.root (hb : β ∈ Set.Ioc 0 betaChi) (h : Single hb.1.le K N L i) :
    Linear.Root hb.1.le (pointDecayConstant * K) N L i := by
  intro q z hq a b ha hb' V hV hv
  have hc := pointDecayConstant_pos
  have hu : g β i ≤ pointDecayConstant * boxDensity (XY.freeState β) (2^i) :=
    Record.Axis.regular_upper (free_regular hb) (one_le_pow₀ one_le_two)
  have hd : 0 ≤ boxDensity (XY.freeState β) (2^i) :=
    div_nonneg (positive hb _).le (by positivity)
  have he := (h q z hq a b ha hb').remove hq.nonneg hd hV hv
  refine (mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he hc.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
