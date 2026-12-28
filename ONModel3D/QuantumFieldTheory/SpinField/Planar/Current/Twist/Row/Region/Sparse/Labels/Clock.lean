module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Labels.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge
import Mathlib.Tactic.Linarith

/-! Choose the history constant using the ordinary records alone.
Only one occupation estimate at that constant is required, with no
dependence on the two selected radii or their distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Label.Production (Clock periodic_of_clock)
open Scaling.Thermal.Length.Marked.Transfer (uniform)

variable {l m : ℕ} {δ a α H ρ F U : ℝ}

theorem LabelsAt.of_clock (hρ : 0 ≤ ρ) (hr : ρ < 3) (hF : 1 ≤ F) (hU : 0 < U)
    (h : Clock ρ F U m) : LabelsAt ρ F :=
  LabelsAt.of_periodic (fun _ hξ => periodic_of_clock hρ hr hF hξ hU h)

theorem comparison_threshold (hl : 4 ≤ l) (ha : 0 < a) (hδ : 12*a ≤ δ)
    (hα : 0 < α) (hα' : α < 1) (hH : 0 < H) (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ F ≥ (1 : ℝ), ∀ {U : ℝ} {m : ℕ}, 0 < U → Clock ρ F U m →
      ∃ C ≥ (1 : ℝ), Compared l δ a α H ρ C := by
  obtain ⟨F,hF,ht⟩ := uniform hα hα' hρ hr hH
  refine ⟨F,hF,?_⟩
  intro U m hU hc
  have hp := LabelsAt.of_clock (by linarith only [hα',hρ]) hr hF hU hc
  exact compared_of_labels hp hl ha hδ hα.le hH hF (.of_forall (ht critical))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
