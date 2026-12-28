module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Score
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! The fixed infinite-volume reference makes every translated
conditional spin table a density on one common pattern space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open LayerBridge.Exterior (read continuous_read)

theorem move_continuous (x : Site) (C : Finset Site) :
    Continuous (movePattern 2 x C) := by
  apply continuous_pi
  intro j
  obtain ⟨i, rfl⟩ := (moveIndex x C).surjective j
  simp only [movePattern_apply]
  exact continuous_apply i

theorem move_integral (hν : IsFreeBoundaryState betaChi ν) (x : Site)
    {f : Pattern 2 (move x C) → ℝ} (hf : Continuous f) :
    (∫ y, f (movePattern 2 x C y) ∂base ν C) = ∫ y, f y ∂base ν (move x C) := by
  have ht : IsTranslationInvariant ν := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact XY.freeState_stationary betaChi_pos.le
  have hc : Continuous fun y => f (movePattern 2 x C y) := hf.comp (move_continuous _ _)
  have hu : Continuous fun σ => f (movePattern 2 x C (read C σ)) := hc.comp (continuous_read _)
  have he (σ : SpinConfiguration 2) :
      movePattern 2 x C (read C (shift x σ)) = read (move x C) σ := by
    funext j
    obtain ⟨i, rfl⟩ := (moveIndex x C).surjective j
    rw [movePattern_apply]
    rfl
  have hm := integral_translate x ν hu
  rw [(translationInvariant_iff ν).mp ht x] at hm
  rw [base, base, integral_map (continuous_read _).measurable.aemeasurable
    hc.aestronglyMeasurable, integral_map (continuous_read _).measurable.aemeasurable
    hf.aestronglyMeasurable]
  simpa only [he] using hm

/-- All conditional patterns are indexed by the original, centered cube. -/
def moving (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site) (r : ℕ) (x : Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 (box r)) :=
  signAverage betaChi ν D (move x (box r)) σ (movePattern 2 x (box r) y)

theorem joint_moving (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : Finset Site) (r : ℕ) (x : Site) :
    Continuous (moving ν D r x).uncurry := by
  let G := fun z : SpinConfiguration 2 × Pattern 2 (box r) =>
    (z.1, movePattern 2 x (box r) z.2)
  have hg : Continuous G := continuous_fst.prodMk
    ((move_continuous x (box r)).comp continuous_snd)
  have he : (moving ν D r x).uncurry =
      (signAverage betaChi ν D (move x (box r))).uncurry ∘ G := by
    funext z
    rfl
  rw [he]
  exact (joint_signAverage betaChi ν D (move x (box r))).comp hg

theorem moving_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site)
    (r : ℕ) (x : Site) (σ : SpinConfiguration 2) (y : Pattern 2 (box r)) :
    0 < moving ν D r x σ y := signAverage_pos _ _ _ _ _ _

variable {r : ℕ} {x : Site}

theorem moving_mass (hν : IsFreeBoundaryState betaChi ν)
    (h : move x (box r) ⊆ D) (σ : SpinConfiguration 2) :
    (∫ y, moving ν D r x σ y ∂base ν (box r)) = 1 := by
  have hc : Continuous (signAverage betaChi ν D (move x (box r)) σ) :=
    continuous_curry σ (joint_signAverage _ _ _ _)
  exact (move_integral hν x hc).trans
    (Collar.sign_mass (resamplesWindow_of_gibbs (free_isGibbs hν) _) h σ)

theorem moving_score (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (D : Finset Site) (r : ℕ) (x : Site) (σ : SpinConfiguration 2) :
    (∫ y, i.gap (moving ν D r x σ y) 1 ∂base ν (box r)) =
      i.score betaChi ν D (move x (box r)) σ := by
  have hc : Continuous (signAverage betaChi ν D (move x (box r)) σ) :=
    continuous_curry σ (joint_signAverage _ _ _ _)
  exact move_integral hν x (i.continuous_gap hc continuous_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
