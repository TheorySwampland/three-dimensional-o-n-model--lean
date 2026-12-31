module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Region

/-! Compare the thermal windows through the six transported records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open Filter MeasureTheory Critical StatisticalMechanics.PhaseDiagram UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer (sites sites_disjoint sites_mono)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Opening (Transports)
open scoped Topology
open Equator.Plane (layer block)
open Equator.Contact.Outer (collarSites)
open Equator.Contact.Outer.Channel (Via)
open Equator.Contact.Outer.Entry (small_cost)
open Surface.Plane.Arm.Collar.Entry (represented_of_realization)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {d : ℝ} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π g (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {F G P Q X Y : Set ℂ} {J : Fin 6 → MeasurableSpace (Field 2)}

include r hS hβ ht ha' hω in
theorem compare_windows (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hP : Sweep.Window P) (hQ : Sweep.Window Q) (ho : IsOpen P) (ho' : IsOpen Q)
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hFP : closure F ⊆ P) (hGQ : closure G ⊆ Q)
    (hPX : closure P ⊆ X) (hQY : closure Q ⊆ Y) (hd : Disjoint X Y)
    (hT : ∀ i, Transports ρ β μ π g
      (fun n => seen (collarSites (sites t ω F) (sites t ω G) (sites t ω P) (sites t ω Q) i n))
      (J i))
    (hJ : J 4 = J 2 ⊔ J 3) (hd' : 0 < d) :
    ∃ u v : ℕ, ∀ᶠ i in atTop,
      ∃ h₁ : sites t ω F i ⊆ sites t ω P i,
      ∃ h₂ : sites t ω G i ⊆ sites t ω Q i,
      ∃ h₃ : Disjoint (sites t ω P i) (sites t ω Q i),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ₀ := Equator.Plane.data (XY.freeState (β i))
        let D := block m (layer n)
        Via (Fin u) (Fin v) d (Mutual.finiteJoint μ₀ D (Equator.Plane.block_disjoint m (h₃.mono h₁ h₂)))
          (Mutual.finiteJoint μ₀ D (Equator.Plane.block_disjoint m h₃)) := by
  obtain ⟨η,hη,hη'⟩ := small_cost hd'
  have hp : P ⊆ X := subset_closure.trans hPX
  have hq : Q ⊆ Y := subset_closure.trans hQY
  obtain ⟨h₁,h₃⟩ := controls r hS hβ ht ha' hω hF hG hP hQ ho
    hX hx hFP hGQ hPX (hd.mono_right hq) (hT 0) (hT 2) hη
  obtain ⟨h₂,h₄⟩ := controls r hS hβ ht ha' hω hG hF hQ hP ho'
    hY hy hGQ hFP hQY (hd.symm.mono_right hp) (hT 1) (hT 3) hη
  have hR := hT 4
  rw [hJ] at hR
  exact Enlarge.Entry.compare r.mesh r.field (hT 5) hR (hT 2) (hT 3)
    (represented_of_realization r hS hβ _) (represented_of_realization r hS hβ _)
    (.of_forall fun i => ⟨sites_mono hP (subset_closure.trans hFP) t ω i,
      sites_mono hQ (subset_closure.trans hGQ) t ω i, sites_disjoint hP hQ (hd.mono hp hq) t ω i⟩)
    h₁ h₂ h₃ h₄ hη hη'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
