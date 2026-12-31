module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Commutant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Separation

/-! The bounded exterior test implies locality and localization
of the entire thermal algebra in each patch with a positive margin. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Filter Set Metric Real
open UniqueCFT.Entropy.Planar UniqueCFT.Entropy.PulseWord.Algebra
open Sweep (position)
open Light.Recover (Localized)
open Light.Plane (InRect rectangle samplePoint compact_rectangle)
open Lower.Surface (fixed_test)

variable {χ : ℕ → Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
  {D : Set ℂ} {P : Patch}

theorem ExteriorTest.localized (h : ExteriorTest χ hV ht) (hd : IsOpen D)
    (hD : Sweep.Window D) (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    (hDP : ∀ᶠ p : Index in V, Lower.Contact.test t (fun _ => (1,0)) D p.1 p.2.1 ⊆ P p.1 p.2.1) :
    Localized V (realize χ hV ht) P (localNet χ hV ht D) := by
  apply Surface.Plane.localized χ hV ht hP
  rintro Q X Y ⟨a,b,hab,hQ⟩ hX hY
  obtain ⟨δ,hδ,hδ'⟩ := (Light.Plane.compact_rectangle a b).exists_cthickening_subset_open hd hab
  apply h.commute hδ hQ _ hX hY
  filter_upwards [hDP] with p hp y hy z hz
  by_contra! hy'
  have hyD := hδ' (mem_cthickening_of_dist_le _ z δ _ hz hy'.le)
  exact (Finset.mem_sdiff.mp hy).2 (hp ((fixed_test hD _ _ _).mpr hyD))

theorem ExteriorTest.margin (h : ExteriorTest χ hV ht) (hd : IsOpen D)
    (hD : Sweep.Window D) (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    (hDP : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
      ∀ a ∈ Lower.Contact.test t (fun _ => (1,0)) D p.1 p.2.1, ∀ b,
        ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) :
    Localized V (realize χ hV ht) P (localNet χ hV ht D) := by
  obtain ⟨δ,hδ,hDP⟩ := hDP
  apply h.localized hd hD hP
  filter_upwards [hDP] with p hp a ha
  exact hp a ha a (by rw [sub_self,norm_zero]; exact (mul_pos (exp_pos _) hδ).le)

theorem ExteriorTest.apart (hTest : ExteriorTest χ hV ht) {D E : Set ℂ}
    (hD : IsOpen D) (hED : Disjoint E D) :
    Apart (localNet χ hV ht E) (localNet χ hV ht D) := by
  rw [localNet_eq]
  apply algebra_apart (fun _ h => operatorsOn_star _ _ _ h)
  rintro _ ⟨P,Y,hP,hY,rfl⟩ _ ⟨Q,X,hQ,hX,rfl⟩
  obtain ⟨a,b,hab,hQ⟩ := hQ
  obtain ⟨K,_,hKE,hP⟩ := InRect.at_set hP
  obtain ⟨δ,hδ,hthick⟩ := (compact_rectangle a b).exists_cthickening_subset_open hD hab
  have hsep : ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z := by
    filter_upwards [hP] with p hp y hy z hz
    apply le_of_not_gt
    intro hd
    exact Set.disjoint_left.mp hED (hKE (hp y hy))
      (hthick (mem_cthickening_of_dist_le _ z δ _ hz hd.le))
  exact (hTest.commute hδ hQ hsep hX hY).symm.eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
