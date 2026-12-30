module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Boxes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Readings

/-! Evaluation on the exact planar observations of each thermal row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Filter MeasureTheory Critical StatisticalMechanics QFTInfra.Foundation
open Recovery (Cut location)
open Recovery.Cell (information)
open Recovery.Block (Generates)
open Recovery.Block.Unit (Rectangular)
open Equator
open StatisticalMechanics.PhaseDiagram
open Equator.Contact.Outer.Entry (seen_flat Estimate)
open Equator.Plane.Bridge (Config)
open Equator.Arm.Opening.Guard (flat_flat)
open Prior (flat)
open Prior.Volume (flat_union flat_disjoint)
open UniqueCFT.Entropy
open Equator.Contact.Outer.Entry.Reveal (seen)
open Window.Ramp (Panel truth)
open UniqueCFT.Entropy (cmi)
open NonGaussian (betaChi)
open scoped Topology

variable {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {D E : Set (Point 2)} {s d : ℝ}

theorem readings (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hs : 0 < s) (hD : Rectangular D) (hE : Rectangular E)
    (h₁ : ∀ x ∈ D, ∀ y ∈ E ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (h₂ : ∀ x ∈ E, ∀ y ∈ D ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (P Z : ℕ → Finset Sweep.Site) :
    ∃ (b c : ℕ → Cut) (j k : ℕ), Generates D μ b ∧ Generates E μ c ∧
      ∀ᶠ i in atTop, ∀ Y : Finset Sweep.Site, Disjoint Y (P i) → Disjoint Y (Z i) →
        ∀ (x : ℝ) (R : Panel),
        (R.support : Set Site) ⊆ (location (a i) ⁻¹' D) ∪ (location (a i) ⁻¹' E) →
        cmi (Window.Ramp.White.H (XY.freeState (β i)) x) (truth (flat Y)) (truth (flat (Z i)) ∪ R.read)
          (truth (flat (P i))) ≤ d^2/8 →
        Estimate (XY.freeState (β i)) (seen ↑(P i ∪ Z i)) (seen ↑(Z i)) (seen ↑Y)
          (fun σ => (Opening.Block.Distance.sample S z a b j i σ,Opening.Block.Distance.sample S z a c k i σ)) d := by
  obtain ⟨b,c,j,k,hb,hc,h⟩ := boxes hS h hd hd' hs hD hE h₁ h₂
    (fun i => flat (P i)) (fun i => flat (Z i))
    (.of_forall fun i => by rw [← flat_union]; exact flat_flat _)
  refine ⟨b,c,j,k,hb,hc,?_⟩
  filter_upwards [h] with i hi Y hY hZ x R hR hI
  rw [seen_flat, seen_flat, seen_flat, flat_union]
  exact hi (flat Y) (flat_disjoint hY) (flat_disjoint hZ) x R hR hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
