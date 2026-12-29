module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Boxes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! Evaluate the two box estimates on the exact planar observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Critical StatisticalMechanics QFTInfra.Foundation
open Recovery (Cut location)
open Recovery.Cell (information)
open Recovery.Block (Generates)
open Recovery.Block.Distance (sample)
open Recovery.Block.Unit (Rectangular)
open Recovery.Relay.Label (planar_box_price)
open Plane.Bridge (Config)
open Arm.Opening.Guard (flat_flat)
open Prior (flat)
open Prior.Volume (flat_union flat_disjoint)
open UniqueCFT.Entropy
open Reveal (seen)
open Window.Ramp (Panel truth)
open UniqueCFT.Entropy (cmi)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {D E : Set (Point 2)} {s d : ℝ}

theorem seen_flat (A : Finset Sweep.Site) :
    seen ↑A = information (flat A : Set Site) := by
  rw [seen_eq_information,flat,Finset.coe_image]

theorem seen_empty : seen ∅ = ⊥ := by
  simpa only [Finset.coe_empty,Plane.block_empty,table_empty,iSup_const] using
    (Reveal.digits_sup ∅).symm

theorem readings (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : 0 < d) (hd' : d ≤ 1)
    (hs : 0 < s) (hD : Rectangular D) (hE : Rectangular E)
    (h₁ : ∀ x ∈ D, ∀ y ∈ E ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (h₂ : ∀ x ∈ E, ∀ y ∈ D ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (P Z : ℕ → Finset Sweep.Site) :
    ∃ (b c : ℕ → Cut) (j k : ℕ), Generates D μ b ∧ Generates E μ c ∧
      ∀ᶠ i in atTop, ∀ Y : Finset Sweep.Site, Disjoint Y (P i) → Disjoint Y (Z i) →
        ∀ (x : ℝ) (R : Panel),
        (R.support : Set Site) ⊆ (location (a i) ⁻¹' D) ∪ (location (a i) ⁻¹' E) →
        cmi (Window.Ramp.White.H ν x) (truth (flat Y)) (truth (flat (Z i)) ∪ R.read)
          (truth (flat (P i))) ≤ d^2/8 →
        Estimate ν (seen ↑(P i ∪ Z i)) (seen ↑(Z i)) (seen ↑Y)
          (fun σ => (sample S z a b j i σ,sample S z a c k i σ)) d := by
  obtain ⟨b,c,j,k,hb,hc,h⟩ := boxes hν hS ha hlim hμ hd hd' hs hD hE h₁ h₂
    (fun i => flat (P i)) (fun i => flat (Z i))
    (.of_forall fun i => by rw [← flat_union]; exact flat_flat _)
  refine ⟨b,c,j,k,hb,hc,?_⟩
  filter_upwards [h] with i hi Y hY hZ x R hR hI
  rw [seen_flat, seen_flat, seen_flat, flat_union]
  exact hi (flat Y) (flat_disjoint hY) (flat_disjoint hZ) x R hR hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
