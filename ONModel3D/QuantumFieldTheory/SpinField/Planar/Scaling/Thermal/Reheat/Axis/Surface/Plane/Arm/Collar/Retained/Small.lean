module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit

/-! Pass the support saving to each free state at a radius inside its mass window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open UniqueCFT.Entropy (cmi)
open Equator.Window.Bridge
open Equator.Window.Ramp (Panel truth)
open Equator.Arm.Opening.Guard (Flat)

open Recovery.Relay.Touch (thinPower thinPower_pos)
open Infrared.Panel.White.Bridge.Limit (excess_tendsto)

private theorem read_apart {A B : Panel} (hab : Disjoint (tags A) (tags B)) :
    Disjoint A.read B.read := by
  rw [← tags_read A,← tags_read B]
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,he⟩ := mem_image.mp hz'
  exact disjoint_left.mp hab hi (Sum.inr.inj he ▸ hj)

theorem small_scaled (htw : Current.BoundedTwist) {M : ℝ} (hM : 0 < M) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ 1 →
        ∀ {c : Site} {J : Finset Site} {A B T : Panel} {δ X H : ℝ},
        0 < X → 0 ≤ H → H/X ≤ M/boxSum (XY.freeState β) r → Flat J →
        A.Fits (move c (box (7*r))) H → B.Fits (move c (box (7*r))) H →
        T.Fits (move c (box (7*r))) H →
        Disjoint (tags T) (tags A) → Disjoint (tags T) (tags B) → Disjoint (tags A) (tags B) →
        0 ≤ δ → (B.support.card:ℝ) ≤ δ*(r:ℝ)^3 →
        cmi (Equator.Window.Ramp.White.H (XY.freeState β) X) A.read
          (truth J ∪ T.read) B.read ≤ K * δ ^ η := by
  obtain ⟨D,C,γ,hD,ha⟩ := Detect.Window.Bridge.calibrated htw
  let b : Length.Band := ⟨betaChi,half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩
  obtain ⟨_,hp,_,_⟩ := ha b _ (Detect.Row.of_band b) 0 (by simp)
  refine ⟨reportCost C D γ M,thinPower γ,reportCost_pos hD hp hM,
    thinPower_pos hp.lower hp.upper,?_⟩
  intro r hr β hm c J A B T δ X H hX hH hScale hJ hA hB hT hta htb hab hδ hs
  have hν := Detect.Row.of_band β
  obtain ⟨G,hg,ho,hG⟩ := ha β _ hν r hm
  rw [cmi_excess _ _ (read_apart hab)]
  refine le_of_tendsto (excess_tendsto hν.pos.le X A.read (truth J ∪ T.read) B.read) ?_
  filter_upwards [eventually_ge_atTop (J ∪ move c (box (20*r)))] with Λ hΛ
  exact finite hD hg ho hG hX hH hScale hM hr hJ (subset_union_left.trans hΛ)
    (subset_union_right.trans hΛ) hA hB hT hta htb hab hδ hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
