module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Margin
import Mathlib.Tactic.NormNum

/-! Choose a single perturbation interval for both a stationary letter estimate and an estimate on all the annular reports. The same tilt is used in both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary

open Real (exp)
open Filter MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu)
open Initial (Margin goal)
open scoped Topology

variable {m n : ℕ} {η χ c B₀ C γ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem two_margins (d : ℕ) {F γ₁ : ℝ} (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hb : 0 ≤ B₀) (hg₁ : 0 < γ₁) (hg : 0 < γ) :
    ∃ y : ℝ, 1 ≤ y ∧ ∃ r > (0:ℝ), ∀ r₀ ∈ Set.Ico (0:ℝ) r,
      Margin d F B₀ γ₁ y r₀ ∧ Margin d C B₀ γ y r₀ ∧ exp r₀ ≤ 3/2 ∧ y*r₀ ≤ 1 := by
  obtain ⟨y,hy,hm⟩ := Initial.margin d (F := max F C) (le_max_of_le_left hF)
    hb (lt_min hg₁ hg)
  have hx : ∀ᶠ x in 𝓝 (0:ℝ), exp x ≤ 3/2 :=
    Real.continuous_exp.continuousAt.eventually_le_const (by norm_num)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hm.and hx)
  refine ⟨y,hy,r,hr,fun x hv => ?_⟩
  obtain ⟨hu,he⟩ := hh (show dist x 0 < r by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hv.1]
    exact hv.2)
  have h := hu hv.1
  exact ⟨h.budget hF (le_max_left _ _) (min_le_left _ _),
    h.budget hC (le_max_right _ _) (min_le_right _ _),he,h.later⟩

theorem both (g : Menu ν m n η χ c) (d k : ℕ)
    (hb : 0 ≤ B₀) (hC : 1 ≤ C) (hg : 0 < γ) :
    ∃ y : ℝ, 1 ≤ y ∧ ∃ r > (0:ℝ), ∀ r₀ ∈ Set.Ico (0:ℝ) r,
      Margin d (amount g + k) B₀ (goal c g.error) y r₀ ∧
      Margin d C B₀ γ y r₀ ∧ exp r₀ ≤ 3/2 ∧ y*r₀ ≤ 1 := by
  have hp : 0 < amount g := Shield.Zoom.cost_pos ..
  have he : 0 < g.error := Real.exp_pos _
  exact two_margins d (add_nonneg hp.le (Nat.cast_nonneg _)) (zero_le_one.trans hC)
    hb (Initial.goal_pos g.cost he) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary
end
