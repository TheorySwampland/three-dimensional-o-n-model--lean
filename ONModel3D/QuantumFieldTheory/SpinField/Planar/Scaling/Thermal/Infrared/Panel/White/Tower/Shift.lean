module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Moving
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Translation acts on both the conditional law and the reference
marginal. The aligned exterior and the common sign commute with this action. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Shift

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read continuous_read ratio)
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (signAverage joint_signAverage)
open Equator.Window.Ramp.Budget.Trial.Relay.Distance (move_continuous)

variable {C : Finset Site}

theorem integral (b : Length.Band) (x : Site) {f : SpinConfiguration 2 → ℝ} (hf : Continuous f) :
    (∫ σ, f (shift x σ) ∂(XY.freeState b).toMeasure) =
      ∫ σ, f σ ∂(XY.freeState b).toMeasure := by
  have h := integral_translate x (XY.freeState b) hf
  rw [(translationInvariant_iff _).mp
    (XY.freeState_stationary (Length.in_band b.property).1.le) x] at h
  exact h.symm

private theorem move_integral (b : Length.Band) (x : Site)
    {f : Pattern 2 (move x C) → ℝ} (hf : Continuous f) :
    (∫ y, f (movePattern 2 x C y) ∂base (XY.freeState b) C) = ∫ y, f y ∂base (XY.freeState b) (move x C) := by
  have hc : Continuous fun y => f (movePattern 2 x C y) := hf.comp (move_continuous _ _)
  have hu : Continuous fun σ => f (movePattern 2 x C (read C σ)) := hc.comp (continuous_read _)
  have he (σ : SpinConfiguration 2) :
      movePattern 2 x C (read C (shift x σ)) = read (move x C) σ := by
    funext j
    obtain ⟨i, rfl⟩ := (moveIndex x C).surjective j
    rw [movePattern_apply]
    rfl
  have hm := integral b x hu
  rw [base, base, integral_map (continuous_read _).measurable.aemeasurable
    hc.aestronglyMeasurable, integral_map (continuous_read _).measurable.aemeasurable
    hf.aestronglyMeasurable]
  simpa only [he] using hm.symm

private theorem density (b : Length.Band) (x : Site) (C : Finset Site)
    (y : Pattern 2 C) (σ : SpinConfiguration 2) :
    conditionalDensity b (move x C) σ (movePattern 2 x C y) =
      conditionalDensity b C (shift x σ) y := by
  unfold conditionalDensity
  rw [weight_move,← integral_movePattern x C]
  simp only [weight_move]

private noncomputable def test (b : ℝ) (C : Finset Site) (y : Pattern 2 C) :
    C(SpinConfiguration 2, ℝ) :=
  ⟨fun σ => conditionalDensity b C σ y,
    (continuous_conditionalDensity 2 C).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩

theorem updated (b : Length.Band) (x : Site) (D C : Finset Site) (σ : SpinConfiguration 2)
    (y : Pattern 2 C) :
    windowDensity 2 (move x C) (b,updateLaw b (move x D) σ) (movePattern 2 x C y) =
      windowDensity 2 C (b,updateLaw b D (shift x σ)) y := by
  rw [windowDensity_apply, windowDensity_apply]
  simp only [density]
  exact (integral_updateLaw b (move x D) σ ((test b C y).comp ⟨_,continuous_shift x⟩)).trans
    ((resample_shift b x D (test b C y) σ).symm.trans
      (integral_updateLaw b D (shift x σ) (test b C y)).symm)

theorem channel_eq (b : Length.Band) (x : Site) (D C : Finset Site) (σ : SpinConfiguration 2)
    (y : Pattern 2 C) :
    channel b (XY.freeState b) (move x D) (move x C) σ (movePattern 2 x C y) =
      channel b (XY.freeState b) D C (shift x σ) y := by
  unfold channel ratio
  dsimp only
  rw [updated b x]
  congr 1
  rw [windowDensity_apply,windowDensity_apply]
  simp only [density]
  exact integral b x (test b C y).continuous

theorem square (b : Length.Band) (x : Site) (D C : Finset Site) (σ : SpinConfiguration 2) :
    Distance.square.score b (XY.freeState b) (move x D) (move x C) σ =
      Distance.square.score b (XY.freeState b) D C (shift x σ) := by
  have hc : Continuous (signAverage b (XY.freeState b) (move x D) (move x C) σ) :=
    continuous_curry σ (joint_signAverage _ _ _ _)
  rw [Distance.score,Distance.score,← move_integral b x
    (Distance.square.continuous_gap hc continuous_const)]
  simp only [signAverage,channel_eq]
  rfl

theorem score (b : Length.Band) (x : Site) (D C : Finset Site) (σ : SpinConfiguration 2) :
    Deficit.score b (move x D) (move x C) σ = Deficit.score b D C (shift x σ) := by
  have he : movePattern 2 x C (aligned C) = aligned (move x C) := by
    funext j
    obtain ⟨i,rfl⟩ := (moveIndex x C).surjective j
    exact movePattern_apply x C (aligned C) i
  unfold Deficit.score
  rw [← he]
  simp only [updated b x]
  rfl

theorem top (b : Length.Band) (x : Site) (D C : Finset Site) :
    Deficit.top b (move x D) (move x C) = Deficit.top b D C := by
  apply le_antisymm
  · exact (score b x D C _).trans_le (Deficit.le_top ..)
  let σ := (Deficit.exists_max b D C).choose
  have he : shift x (shift (-x) σ) = σ := by
    funext i
    simp [shift,← add_assoc]
  have h := Deficit.le_top b (move x D) (move x C) (shift (-x) σ)
  rw [score,he] at h
  exact h

theorem loss (b : Length.Band) (x : Site) (D C : Finset Site) (σ : SpinConfiguration 2) :
    Deficit.loss b (move x D) (move x C) σ = Deficit.loss b D C (shift x σ) := by
  rw [Deficit.loss,Deficit.loss,score,top]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Shift
