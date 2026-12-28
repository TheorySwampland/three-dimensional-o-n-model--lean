module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Pins
import Mathlib.Tactic.Ring

/-! A Gibbs wall is a valid local predictor simultaneously for all exterior pins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord free_density continuous_splice)
open Thermal.Dose (arm arm_translate)

variable {β : ℝ} {Λ : Finset Site}
  {ι : Type} [Fintype ι] (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)

private theorem spin_pins {U : Finset Site} (hD : ∀ y ∈ D, y.val ∉ U) :
    Pins U (fun η => splice D η ξ) where
  cont := (continuous_splice D).comp (continuous_id.prodMk continuous_const)
  inside η y hy := by
    have hx : y ∉ D := fun hz => hD y hz hy
    simp [splice,hx]
  outside η τ he y hy := by
    by_cases h : y ∈ D <;> simp [splice,h,he y hy]

theorem wall (hβ : β ∈ Set.Icc 0 betaChi) {G : ℕ → ℝ} {x : ↥Λ} {r : ℕ}
    (hG : arm betaChi (box r) 0 ≤ G r)
    (hn : move x.val (box (r+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box r)) :
    (frame A D ξ).Wall (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure G x r := by
  intro i
  let T := frame A D ξ
  let U := move x.val (box r)
  let F := siteTest x.val i
  let P := fun η => splice D η ξ
  let Z := fun η => fillRegion Λ XY.aligned (P η)
  let V := fun η => resample β U F (Z η)
  have hx : x.val ∈ U := gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))
  have hs : neighborhood U ⊆ Λ := (surround _ _).trans hn
  have hp : Pins U P := spin_pins D ξ hD
  have hv : Test V (G r) := by
    refine ⟨((continuous_resample β U F).comp ((continuous_fill Λ XY.aligned).comp hp.cont)).measurable,
      fun η => ?_⟩
    exact (site_bound hβ hx i (Z η)).trans ((arm_translate betaChi (box r) x.val).le.trans hG)
  refine ⟨V,hv,?_,?_⟩
  · intro σ τ h
    apply site_local β hx i
    intro y hy
    have hm := hs hy
    have ht : σ ⟨y,hm⟩ = τ ⟨y,hm⟩ := h ⟨y,hm⟩ (gap_le.mpr (surround _ _ hy))
    change fillRegion Λ XY.aligned (P σ) y = fillRegion Λ XY.aligned (P τ) y
    simp [fillRegion,hm,P,splice,ht]
  intro Y B hy he
  have hh := Pins.centered β hs F hp hy fun σ τ h =>
    he σ τ (fun y hxy => h y (fun hu => (not_le_of_gt hxy) (gap_le.mpr hu)))
  have hF (η) : F (Z η) = T.spin x i η := by
    change (fillRegion Λ XY.aligned (P η) x.val).val i = (P η x).val i
    simp [fillRegion]
  let μ := (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure
  apply sub_eq_zero.mp
  rw [← integral_sub ((T.test x i).mul hy |>.integrable μ)
    ((hv.mul hy).integrable μ),Bridge.integral_hidden]
  simp only [free_density]
  apply div_eq_zero_iff.mpr
  left
  refine Eq.trans ?_ hh
  change (∫ η, (T.spin x i η * Y η - V η * Y η) * weight β Λ 0 (P η) ∂reference 2 Λ) = _
  apply integral_congr_ae
  filter_upwards with η
  change (T.spin x i η * Y η - V η * Y η) * weight β Λ 0 (P η) =
    ((F (Z η)- V η) * weight β Λ 0 (P η)) * Y η
  rw [hF]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
