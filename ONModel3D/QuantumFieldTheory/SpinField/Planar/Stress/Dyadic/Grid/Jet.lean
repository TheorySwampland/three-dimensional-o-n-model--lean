module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Third

/-! # Derivative bounds and common support for rigid profiles -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Matrix
open scoped ContDiff

theorem exists_derivative_bound (W : Grid.Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, ‖z‖ ≤ 1 / 2 →
      ‖fderiv ℝ W.value z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ W.value) z‖ ≤ C := by
  have hc := isCompact_closedBall (0 : Point 2) (1 / 2)
  have h₁ := W.smooth.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn h₁.continuous.continuousOn
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn h₂.continuous.continuousOn
  refine ⟨1 + |A| + |B|, by positivity, fun z hz => ?_⟩
  have hm : z ∈ Metric.closedBall (0 : Point 2) (1 / 2) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  refine ⟨(hA z hm).trans ?_, (hB z hm).trans ?_⟩ <;>
    linarith [le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B]

def derivativeBound (W : Grid.Window) := (exists_derivative_bound W).choose

theorem derivativeBound_pos (W : Grid.Window) : 0 < derivativeBound W :=
  (exists_derivative_bound W).choose_spec.1

theorem derivative_le (W : Grid.Window) {z : Point 2} (hz : ‖z‖ ≤ 1 / 2) :
    ‖fderiv ℝ W.value z‖ ≤ derivativeBound W ∧
    ‖fderiv ℝ (fderiv ℝ W.value) z‖ ≤ derivativeBound W :=
  (exists_derivative_bound W).choose_spec.2 z hz

variable {W : Grid.Window} {g : SpinGroup 3} {k : ℝ} {x y : Point 2}
    {X Y Z : Motion}

theorem generator_orient (hy : generator W k g x X y ≠ 0) :
    ‖orient g⁻¹ y‖ ≤ 1 / 2 := by
  rw [← dist_zero_right, ← Metric.mem_closedBall]
  apply W.support
  by_contra h
  exact hy (by rw [generator, fderiv_of_notMem_tsupport ℝ h]; rfl)

theorem ordered_orient (hy : orderedProfile W k g x X Y y ≠ 0) :
    ‖orient g⁻¹ y‖ ≤ 1 / 2 := by
  rw [← dist_zero_right, ← Metric.mem_closedBall]
  apply W.support
  by_contra h
  have h' : orient g⁻¹ y ∉ tsupport (fderiv ℝ W.value) :=
    fun hs => h (tsupport_fderiv_subset ℝ hs)
  apply hy
  simp only [orderedProfile, fderiv_of_notMem_tsupport ℝ h',
    fderiv_of_notMem_tsupport ℝ h, zero_apply, add_zero]

theorem third_orient (hy : thirdProfile W k g x X Y Z y ≠ 0) :
    ‖orient g⁻¹ y‖ ≤ 1 / 2 := by
  have hm : y ∈ tsupport (orderedProfile W k g x Y Z) := by
    by_contra h
    exact hy (by rw [thirdProfile, fderiv_of_notMem_tsupport ℝ h]; rfl)
  exact closure_minimal (s := Function.support (orderedProfile W k g x Y Z))
    (t := {p | ‖orient g⁻¹ p‖ ≤ 1 / 2}) (fun _ h => ordered_orient h)
    (isClosed_le (orient g⁻¹).continuous.norm continuous_const) hm

theorem orient_support {g : SpinGroup 3} (hy : ‖orient g y‖ ≤ 1 / 2) : ‖y‖ ≤ 1 :=
  (Grid.le_turn g y).trans (by change 2 * ‖orient g y‖ ≤ 1; linarith)

theorem generator_support (hy : generator W k g x X y ≠ 0) : ‖y‖ ≤ 1 :=
  orient_support (generator_orient hy)

theorem orderedProfile_support (hy : orderedProfile W k g x X Y y ≠ 0) : ‖y‖ ≤ 1 :=
  orient_support (ordered_orient hy)

theorem thirdProfile_support (hy : thirdProfile W k g x X Y Z y ≠ 0) : ‖y‖ ≤ 1 :=
  orient_support (third_orient hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
