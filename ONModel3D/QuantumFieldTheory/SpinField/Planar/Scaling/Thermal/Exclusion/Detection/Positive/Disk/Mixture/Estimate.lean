module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Small

/-! Split the true event by the inner posterior. The resulting
estimate uses only a scalar envelope, the information in this
outcome and its redraw probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

namespace Report

variable (A : Report) {t δ : ℝ}

theorem estimate {s : Set Angle} (hs : MeasurableSet[observed 2 (plane 0)] s)
    (ht : 0 ≤ t) (hi : A.information S ≠ ∞)
    (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    (∫ σ in s, A.value σ ∂vacuum) ≤
      2 * A.excess t + (A.information S).toReal + (2 * Real.exp 1 * δ) * t := by
  let B := A.large t h
  have hb := A.large_plane t h
  have hm : s ⊆ B ∪ s \ B := by
    intro x hx
    by_cases hx' : x ∈ B
    · exact Or.inl hx'
    exact Or.inr ⟨hx,hx'⟩
  have hu := (measureReal_mono (μ := A.original) hm).trans (measureReal_union_le _ _)
  rw [A.true_mass hs.1,A.true_mass hb.1,A.true_mass (hs.diff hb).1] at hu
  have ha := (A.compare S (hs.diff hb) hi).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (A.small_event S hs.1 ht hd hr) (Real.exp_pos _).le))
  exact (hu.trans (add_le_add (A.large_mass t h) ha)).trans_eq (by ring)

end Report
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
