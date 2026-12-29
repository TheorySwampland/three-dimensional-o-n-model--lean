module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.BoxPrice

/-! One pair of finite magnetic readings controls every later choice
of exterior layer and every covered report. -/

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
open Arm.Opening.Guard (Flat)
open Window.Ramp (Panel truth)
open UniqueCFT.Entropy (cmi)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {D E : Set (Point 2)} {s d : ℝ}

theorem boxes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : 0 < d) (hd' : d ≤ 1)
    (hs : 0 < s) (hD : Rectangular D) (hE : Rectangular E)
    (h₁ : ∀ x ∈ D, ∀ y ∈ E ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (h₂ : ∀ x ∈ E, ∀ y ∈ D ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (P Z : ℕ → Finset Site) (hf : ∀ᶠ i in atTop, Flat (P i ∪ Z i)) :
    ∃ (b c : ℕ → Cut) (j k : ℕ), Generates D μ b ∧ Generates E μ c ∧
      ∀ᶠ i in atTop, ∀ (Y : Finset Site), Disjoint Y (P i) → Disjoint Y (Z i) →
        ∀ (x : ℝ) (R : Panel),
        (R.support : Set Site) ⊆ (location (a i) ⁻¹' D) ∪ (location (a i) ⁻¹' E) →
        cmi (Window.Ramp.White.H ν x) (truth Y) (truth (Z i) ∪ R.read) (truth (P i)) ≤ d^2/8 →
        Estimate ν (information (↑(P i ∪ Z i) : Set Site)) (information ↑(Z i)) (information ↑Y)
          (fun σ => (sample S z a b j i σ,sample S z a c k i σ)) d := by
  let T (i : ℕ) := P i ∪ Z i
  obtain ⟨b,hb,K,hK,hb'⟩ := planar_box_price (T := T) hν hS ha hlim hμ hD hs h₁ hf
  obtain ⟨c,hc,H,hH,hc'⟩ := planar_box_price (T := T) hν hS ha hlim hμ hE hs h₂ hf
  obtain ⟨j,hj⟩ := (hb' d hd).exists
  obtain ⟨k,hk⟩ := (hc' d hd).exists
  refine ⟨b,c,j,k,hb,hc,?_⟩
  filter_upwards [hK,hH,hj,hk] with i hi hi' hkj hhk Y hYP hYZ x R hr ht
  exact spin_estimate hν hYP hYZ hr hkj.1 hhk.1 hi hi' hd hd' ht hkj.2.le hhk.2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
