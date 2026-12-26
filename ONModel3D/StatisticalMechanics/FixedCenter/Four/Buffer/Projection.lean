module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Definition
import Mathlib.Tactic.Positivity

/-! Gaussian marginals of the free law on one edge. In particular
the terminal evaluation is meaningful also for the empty mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {m : ℕ} {β Δ : ℝ}

theorem center_preserving (β : ℝ) (m : ℕ) (Δ : ℝ) (l : Bool) :
    MeasurePreserving (fun x => x.1 l) (law β m Δ) (Normal.gauss β 0) := by
  unfold law
  exact (measurePreserving_eval (fun _ : Bool => Normal.gauss β 0) l).comp measurePreserving_fst

theorem arm_preserving (β : ℝ) (m : ℕ) (Δ : ℝ) (i : Arm) :
    MeasurePreserving (fun x => x.2 i) (law β m Δ) (Polar.law m Δ 0) := by
  unfold law
  exact (measurePreserving_eval (fun _ : Arm => Polar.law m Δ 0) i).comp measurePreserving_snd

theorem leaf_preserving (β : ℝ) (hΔ : 0 < Δ) (i : Arm) (j : Fin m) :
    MeasurePreserving (fun x => x.2 i j) (law β m Δ) (Normal.gauss (Polar.time Δ j) 1) :=
  (Polar.centered hΔ j).comp (arm_preserving β m Δ i)

theorem last_preserving (β : ℝ) (m : ℕ) (hΔ : 0 < Δ) (i : Arm) :
    MeasurePreserving (fun x => Polar.last (x.2 i)) (law β m Δ) (Normal.gauss (m*Δ) 1) :=
  (Polar.last_centered m hΔ).comp (arm_preserving β m Δ i)

theorem time_pos (hΔ : 0 < Δ) (j : Fin m) : 0 < Polar.time Δ j := by
  unfold Polar.time
  positivity

theorem time_le (hΔ : 0 < Δ) (j : Fin m) : Polar.time Δ j ≤ (m:ℝ)*Δ := by
  unfold Polar.time
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hΔ.le

theorem transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} {f : Y → ℝ} {D : ℝ}
    (hg : MeasurePreserving g μ ν) (h : Integrable f ν ∧ (∫ y, f y ∂ν) ≤ D) :
    Integrable (fun x => f (g x)) μ ∧ (∫ x, f (g x) ∂μ) ≤ D := by
  refine ⟨hg.integrable_comp_of_integrable h.1,?_⟩
  have he : (∫ y, f y ∂ν) = ∫ x, f (g x) ∂μ := by
    rw [← hg.map_eq]
    exact integral_map hg.measurable.aemeasurable (by rw [hg.map_eq]; exact h.1.aestronglyMeasurable)
  exact he.ge.trans h.2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
