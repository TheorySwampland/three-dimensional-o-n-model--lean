module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Result

/-! The closed interval from susceptibility divergence to the onset of order.
The comparison of free two-point functions transfers *absolute* lower bounds
from its left endpoint. It does not compare ratios at two different radii. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

open PhaseDiagram QuantumFieldTheory.SpinField
open PhaseDiagram.Threshold (betaChi)
open NonGaussian.Threshold (free_at_chi betaChi_eq betaChi_pos)

/-- The full free boundary-phase input, including the two endpoints. -/
theorem boundary {β : ℝ} (hβ : β ∈ Set.Icc betaChi (criticalBeta 2)) :
    NonGaussian.IsBoundaryPhase β := by
  have hd : β ∈ PhaseDiagram.Threshold.freeDivergence := by
    rw [PhaseDiagram.Threshold.freeDivergence_eq_Ici]
    exact hβ.1
  have hp := PhaseDiagram.Threshold.betaChi_pos.trans_le hβ.1
  exact NonGaussian.Threshold.boundaryPhase_of_divergent hp (zero_two_of_le hp hβ.2)
    (XY.freeState_free hp.le) hd.2

/-- A single power strictly above three halves for the susceptibility
and the corresponding lower bound at every point in the same cube. -/
theorem lower :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < c ∧ ∀ β : ℝ, betaChi ≤ β →
      ∀ R : ℕ, 1 ≤ R → c * (R : ℝ) ^ (3/2+δ) ≤ boxSum (XY.freeState β) R ∧
        ∀ x ∈ box R, c * (R : ℝ) ^ (-3/2+δ) ≤ correlation (XY.freeState β) x := by
  obtain ⟨α,hα,hα',hp⟩ := Planar.Current.Twist.Row.Aperture.prepare (le_refl 4)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hM,hw⟩ :=
    hp (Planar.Current.Field.Time.bound le_rfl hα hα') _ free_at_chi
  obtain ⟨δ,c,hδ,hδ',hc,h⟩ :=
    Planar.Scaling.Record.Axis.strict_of_weight free_at_chi hM hw
  refine ⟨δ,c,hδ,hδ',hc,fun β hb R hR => ?_⟩
  have hm := PhaseDiagram.Threshold.free_twoPoint_mono betaChi_pos.le
    (betaChi_eq.trans_le hb)
  exact ⟨(h R hR).1.trans (Finset.sum_le_sum fun x _ => hm x),
    fun x hx => ((h R hR).2 x hx).trans (hm x)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
