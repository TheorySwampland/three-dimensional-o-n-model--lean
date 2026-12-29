module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact interior rectangles test every exterior operator of a fitted lattice patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (Hilbert origin localNet realize observe Tested InRect rectangle samplePoint)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν)
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

open UniqueCFT.Entropy.Sweep
open Metric Light.Recover

variable {hν hV ht} {D : Set ℂ} {P : Patch}

theorem fixed_test (hD : Sweep.Window D) (i n : ℕ) (x : Sweep.Site) :
    x ∈ Contact.test t (fun _ => (1,0)) D i n ↔ samplePoint t i x ∈ D := by
  change x ∈ sites (1,0) (magnify (exp (t i)) D) ↔ _
  rw [mem_sites (hD.magnify (exp_pos _)).bounded]
  have he : position (1,0) x = embed x := by simp [position]
  rw [he,samplePoint,exp_neg]
  constructor
  · rintro ⟨z,hz,hx⟩
    rw [← hx,inv_smul_smul₀ (exp_pos _).ne']
    exact hz
  · exact fun hx => ⟨_,hx,smul_inv_smul₀ (exp_pos _).ne' _⟩

theorem ExteriorTest.localized (h : ExteriorTest hν hV ht) (hd : IsOpen D)
    (hD : Sweep.Window D) (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    (hDP : ∀ᶠ p : Index in V, Contact.test t (fun _ => (1,0)) D p.1 p.2.1 ⊆ P p.1 p.2.1) :
    Localized V (realize hν hV ht) P (localNet hν hV ht D) := by
  apply Light.Plane.localized hν hV ht hP
  rintro Q X Y ⟨a,b,hab,hQ⟩ hX hY
  obtain ⟨δ,hδ,hδ'⟩ := (Light.Plane.compact_rectangle a b).exists_cthickening_subset_open hd hab
  apply h.commute hδ hQ _ hX hY
  filter_upwards [hDP] with p hp y hy z hz
  by_contra! hy'
  have hyD := hδ' (mem_cthickening_of_dist_le _ z δ _ hz hy'.le)
  exact (Finset.mem_sdiff.mp hy).2 (hp ((fixed_test hD _ _ _).mpr hyD))

theorem ExteriorTest.margin (h : ExteriorTest hν hV ht) (hd : IsOpen D)
    (hD : Sweep.Window D) (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    (hDP : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
      ∀ a ∈ Contact.test t (fun _ => (1,0)) D p.1 p.2.1, ∀ b,
        ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) :
    Localized V (realize hν hV ht) P (localNet hν hV ht D) := by
  obtain ⟨δ,hδ,hDP⟩ := hDP
  apply h.localized hd hD hP
  filter_upwards [hDP] with p hp a ha
  exact hp a ha a (by rw [sub_self,norm_zero]; exact (mul_pos (exp_pos _) hδ).le)

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
