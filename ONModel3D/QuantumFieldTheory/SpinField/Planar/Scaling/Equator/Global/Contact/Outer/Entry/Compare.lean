module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Region

/-! The six transported projections suffice for the comparison on
one converging sequence. The record sizes precede all three limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Critical StatisticalMechanics UniqueCFT.Entropy
open Plane.Bridge (Config)
open Recovery.Plane (Realization Transports)
open Plane (layer block)
open Channel (Via)
open Recovery.Strong.Mesh (field)
open Reveal (seen)
open NonGaussian (betaChi)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {d : ℝ} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {F G P Q X Y : Set ℂ} {J : Fin 6 → MeasurableSpace (Field 2)}

include r hν hS ha hlim hμ ht ha' hω in
theorem compare_windows (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hP : Sweep.Window P) (hQ : Sweep.Window Q) (ho : IsOpen P) (ho' : IsOpen Q)
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hFP : closure F ⊆ P) (hGQ : closure G ⊆ Q)
    (hPX : closure P ⊆ X) (hQY : closure Q ⊆ Y) (hd : Disjoint X Y)
    (hT : ∀ i, Transports ρ ν.toMeasure μ π g
      (fun n => seen (collarSites (sites t ω F) (sites t ω G) (sites t ω P) (sites t ω Q) i n))
      (J i))
    (hJ : J 4 = J 2 ⊔ J 3) (hd' : 0 < d) :
    ∃ u v : ℕ, ∀ᶠ i in atTop,
      ∃ h₁ : sites t ω F i ⊆ sites t ω P i,
      ∃ h₂ : sites t ω G i ⊆ sites t ω Q i,
      ∃ h₃ : Disjoint (sites t ω P i) (sites t ω Q i),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ₀ := Plane.data ν
        let D := block m (layer n)
        Via (Fin u) (Fin v) d (Mutual.finiteJoint μ₀ D (Plane.block_disjoint m (h₃.mono h₁ h₂)))
          (Mutual.finiteJoint μ₀ D (Plane.block_disjoint m h₃)) := by
  obtain ⟨η,hη,hη'⟩ := small_cost hd'
  have hp : P ⊆ X := subset_closure.trans hPX
  have hq : Q ⊆ Y := subset_closure.trans hQY
  obtain ⟨h₁,h₃⟩ := controls r hν hS ha hlim hμ ht ha' hω hF hG hP hQ ho
    hX hx hFP hGQ hPX (hd.mono_right hq) (hT 0) (hT 2) hη
  obtain ⟨h₂,h₄⟩ := controls r hν hS ha hlim hμ ht ha' hω hG hF hQ hP ho'
    hY hy hGQ hFP hQY (hd.symm.mono_right hp) (hT 1) (hT 3) hη
  have hR := hT 4
  rw [hJ] at hR
  exact Entry.compare r.mesh r.field (hT 5) hR (hT 2) (hT 3)
    (represented_of_realization hS hlim r _) (represented_of_realization hS hlim r _)
    (.of_forall fun i => ⟨sites_mono hP (subset_closure.trans hFP) t ω i,
      sites_mono hQ (subset_closure.trans hGQ) t ω i, sites_disjoint hP hQ (hd.mono hp hq) t ω i⟩)
    h₁ h₂ h₃ h₄ hη hη'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
