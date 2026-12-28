module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Average

/-!
# Independence after removing all edges of a cut

The volume has two factors on disjoint coordinate sets. One factor
can then be integrated under its own normalized free distribution.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

theorem independent {U : Table I} (hw : Positive W) (hv : Continuous V)
    (he : ∀ z, U z = W z * V z) (hW : Reads W S) (hV : Away V S)
    (hf : Continuous F) (hg : Continuous G) (hF : Reads F S) (hG : Away G S) :
    average U (fun z => F z * G z) = average W F * average U G := by
  have h₀ : Reads V Sᶜ := fun _ _ he => hV _ _ fun _ hi => he _ (Finset.mem_compl.mpr hi)
  have h₁ : Reads G Sᶜ := fun _ _ he => hG _ _ fun _ hi => he _ (Finset.mem_compl.mpr hi)
  have h₂ := h₁.mul h₀
  have hc := hg.fun_mul hv
  have hi : (∫ z, F z * G z * U z ∂XY.product I) =
      (∫ z, F z * W z ∂XY.product I) * ∫ z, G z * V z ∂XY.product I := by
    rw [← integral_independent (disjoint_compl_right (a := S))
      (hf.fun_mul hw.cont) hc (hF.mul hW) h₂]
    simp only [he, mul_mul_mul_comm (F _) (G _)]
  have hj : (∫ z, G z * U z ∂XY.product I) =
      (∫ z, W z ∂XY.product I) * ∫ z, G z * V z ∂XY.product I := by
    rw [← integral_independent (disjoint_compl_right (a := S)) hw.cont hc hW h₂]
    simp only [he, mul_left_comm (G _) (W _)]
  simp only [average, hi, hj, ← mul_div_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (total_pos hw.cont hw.pos).ne']

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
