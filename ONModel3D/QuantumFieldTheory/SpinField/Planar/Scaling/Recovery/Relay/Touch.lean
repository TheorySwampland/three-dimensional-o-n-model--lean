module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

/-! On the full lattice, conditioning on any planar record and a base
report leaves only a positive power of the volume of the thin report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open UniqueCFT.Entropy (cmi)
open Equator.Window.Bridge
open Equator.Window.Ramp (Panel truth)
open Equator.Arm.Opening.Guard (Flat)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {M : ℝ}

private theorem read_apart {A B : Panel} (hab : Disjoint (tags A) (tags B)) :
    Disjoint A.read B.read := by
  rw [← tags_read A,← tags_read B]
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,he⟩ := mem_image.mp hz'
  exact disjoint_left.mp hab hi (Sum.inr.inj he ▸ hj)

theorem small (hμ : IsFreeBoundaryState betaChi μ) (hM : 0 < M) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ {c : Site} {J : Finset Site} {A B T : Panel} {δ : ℝ},
        Flat J →
        A.Fits (move c (box (7*r))) M → B.Fits (move c (box (7*r))) M →
        T.Fits (move c (box (7*r))) M →
        Disjoint (tags T) (tags A) → Disjoint (tags T) (tags B) → Disjoint (tags A) (tags B) →
        0 ≤ δ → (B.support.card:ℝ) ≤ δ*(r:ℝ)^3 →
        cmi (Equator.Window.Ramp.White.table hμ (boxSum μ r)).H A.read
          (truth J ∪ T.read) B.read ≤ K * δ ^ η := by
  obtain ⟨D,C,ν,a⟩ := calibrated hμ
  refine ⟨reportCost C D ν M,thinPower ν,reportCost_pos a hM,
    thinPower_pos a.profile.lower a.profile.upper,?_⟩
  intro r hr c J A B T δ hJ ha hb ht hta htb hab hδ hB
  change cmi (Equator.Window.Ramp.White.H μ (boxSum μ r)) .. ≤ _
  rw [cmi_excess _ _ (read_apart hab)]
  refine le_of_tendsto (excess_limit hμ (boxSum μ r) A.read (truth J ∪ T.read) B.read) ?_
  filter_upwards [eventually_ge_atTop (J ∪ move c (box (20*r)))] with Λ hΛ
  exact finite a hM hr hJ (subset_union_left.trans hΛ) (subset_union_right.trans hΛ)
    ha hb ht hta htb hab hδ hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
end
