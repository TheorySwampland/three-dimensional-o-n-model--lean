module

public import ONModel3D.StatisticalMechanics.Cylinder.Zoom.Compact
import Mathlib.Tactic

/-! Removing the common transverse cutoff in Gaussian probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom

open MeasureTheory Set Filter Rotor Chart Direction
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+} {β ρ C b ε : ℝ} {r : ℕ}

theorem tail_limit (N : ℕ+) (ρ C : ℝ) (r : ℕ) :
    Tendsto (fun R : ℝ =>
      ∫ _a in (Metric.closedBall (0 : Field N) R)ᶜ, C ∂law N r ρ) atTop (𝓝 0) := by
  let s := fun R : ℝ => (Metric.closedBall (0 : Field N) R)ᶜ
  have hu : ⋂ R, s R = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact (mem_iInter.mp hx (dist x 0)) (Metric.mem_closedBall.mpr le_rfl)
  have hs : Antitone s := fun _ _ h => compl_subset_compl.mpr (Metric.closedBall_subset_closedBall h)
  have h := tendsto_setIntegral_of_antitone
    (fun R => (show MeasurableSet (s R) from measurableSet_closedBall.compl)) hs
    ⟨0, (integrable_const (μ := law N r ρ) C).integrableOn⟩
  rw [hu, setIntegral_empty] at h
  exact h

theorem gaussian_trim (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ G : Field N → ℂ, StronglyMeasurable G → (∀ a, ‖G a‖ ≤ C) →
      ‖multiplier N ρ r • (∫ a in Metric.closedBall 0 R, profile ρ r a • G a) -
        ∫ a, G a ∂law N r ρ‖ < ε := by
  filter_upwards [(tail_limit N ρ C r).eventually_lt_const he] with R hR
  intro G hm hg
  have hI : Integrable G (law N r ρ) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ hg)
  let A := Metric.closedBall (0 : Field N) R
  have hA : MeasurableSet A := measurableSet_closedBall
  rw [← setIntegral_law hρ hr hA G, ← integral_add_compl hA hI, sub_add_cancel_left, norm_neg]
  exact lt_of_le_of_lt
    (norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ hg)) hR

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom
end
