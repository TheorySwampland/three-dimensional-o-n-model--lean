module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite

/-! A change of the common noise unit preserves the reported channel.
This allows the information bound to use a cube containing both tables
while the actual tables retain the unit of their original finer cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open UniqueCFT.Entropy (cmi)
open Equator.Window.Bridge
open Equator.Window.Ramp (Panel truth Label)
open Equator.Window.Ramp.White (Tag labels)
open Equator.Arm.Opening.Guard (Flat)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {M X Z : ℝ}
    {J : Finset Site} {A B T : Panel}

private theorem unit_disjoint (hx : X ≠ 0) (hz : Z ≠ 0)
    (hab : Disjoint (tags A) (tags B)) :
    Disjoint (tags (panelUnit A X Z)) (tags (panelUnit B X Z)) := by
  let f (p : Tag) : Tag := (p.1,p.2/X*Z)
  have he (P : Panel) : tags (panelUnit P X Z) = (tags P).image f := by
    simp only [tags,panelUnit,image_image,Function.comp_def,f]
  have hi : Function.Injective f := by
    intro a b h
    have hf := congrArg (Prod.fst : Tag → Site) h
    have hs := congrArg (Prod.snd : Tag → ℝ) h
    refine Prod.ext hf ?_
    exact (div_left_inj₀ hx).mp (mul_right_cancel₀ hz hs)
  rw [he,he,Finset.disjoint_image hi]
  exact hab

private theorem unit_excess (hμ : IsFreeBoundaryState betaChi μ) (hx : 0 < X) (hz : 0 < Z)
    (hta : Disjoint (tags T) (tags A)) (htb : Disjoint (tags T) (tags B))
    (hab : Disjoint (tags A) (tags B)) :
    excess μ X A.read (truth J ∪ T.read) B.read =
      excess μ Z (panelUnit A X Z).read (truth J ∪ (panelUnit T X Z).read)
        (panelUnit B X Z).read := by
  refine tendsto_nhds_unique_of_eventuallyEq (excess_limit hμ X _ _ _) (excess_limit hμ Z _ _ _) ?_
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop A.support,
    eventually_ge_atTop B.support,eventually_ge_atTop T.support] with Λ hJ ha hb ht
  have h₁ := (Layout.of_panel T X ht).excess_eq (Layout.of_panel A X ha)
    (Layout.of_panel B X hb) XY.aligned betaChi_pos.le hJ hta htb hab
  have h₂ := (Layout.of_panel (panelUnit T X Z) Z ht).excess_eq
    (Layout.of_panel (panelUnit A X Z) Z ha) (Layout.of_panel (panelUnit B X Z) Z hb)
    XY.aligned betaChi_pos.le hJ (unit_disjoint hx.ne' hz.ne' hta)
    (unit_disjoint hx.ne' hz.ne' htb) (unit_disjoint hx.ne' hz.ne' hab)
  simp only [labels,tags_read] at h₁ h₂
  rw [panelUnit_panel T X Z hz ht,panelUnit_panel A X Z hz ha,panelUnit_panel B X Z hz hb] at h₂
  exact h₁.trans h₂.symm

theorem small_scaled (hμ : IsFreeBoundaryState betaChi μ) (hM : 0 < M) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧
      ∀ {r : ℕ}, 1 ≤ r →
        ∀ {c : Site} {J : Finset Site} {A B T : Panel} {δ X W : ℝ},
          0 < X → W/X ≤ M/boxSum μ r → Flat J →
          A.Fits (move c (box (7*r))) W → B.Fits (move c (box (7*r))) W →
          T.Fits (move c (box (7*r))) W →
          Disjoint (tags T) (tags A) → Disjoint (tags T) (tags B) → Disjoint (tags A) (tags B) →
          0 ≤ δ → (B.support.card:ℝ) ≤ δ*(r:ℝ)^3 →
          cmi (Equator.Window.Ramp.White.table hμ X).H A.read (truth J ∪ T.read) B.read ≤
            K * δ ^ η := by
  obtain ⟨K,η,hK,hη,h⟩ := small hμ hM
  refine ⟨K,η,hK,hη,?_⟩
  intro r hr c J A B T δ X W hx hp hJ ha hb ht hta htb hab hδ hB
  let Z := boxSum μ r
  have hz : 0 < Z := boxSum_pos hμ r
  have hab' := unit_disjoint hx.ne' hz.ne' hab
  have h' := h hr hJ (panelUnit_fits hx hz hp ha) (panelUnit_fits hx hz hp hb)
    (panelUnit_fits hx hz hp ht) (unit_disjoint hx.ne' hz.ne' hta)
    (unit_disjoint hx.ne' hz.ne' htb) hab' hδ hB
  have hd : Disjoint A.read B.read := by
    simpa only [tags_read] using (Finset.disjoint_image (f := (Sum.inr : Tag → Label))
      Sum.inr_injective).mpr hab
  have hd' : Disjoint (panelUnit A X Z).read (panelUnit B X Z).read := by
    simpa only [tags_read] using (Finset.disjoint_image (f := (Sum.inr : Tag → Label))
      Sum.inr_injective).mpr hab'
  change cmi (Equator.Window.Ramp.White.H μ Z) .. ≤ _ at h'
  change cmi (Equator.Window.Ramp.White.H μ X) .. ≤ _
  rw [cmi_excess _ _ hd',← unit_excess hμ hx hz hta htb hab] at h'
  rwa [cmi_excess _ _ hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
end
