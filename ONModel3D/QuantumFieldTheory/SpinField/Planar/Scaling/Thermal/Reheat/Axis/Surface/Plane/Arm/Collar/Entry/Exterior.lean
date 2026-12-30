module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Readings
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Screen.Ring

/-! The retained reports on the two off-plane boxes bound the actual observations on the exterior and on disjoint rings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Filter MeasureTheory Critical StatisticalMechanics QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (Cut)
open Recovery.Block (Generates)
open Equator
open Equator.Plane.Bridge (Config)
open Equator.Plane (place layer)
open Prior (flat)
open UniqueCFT.Entropy
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Entry (Estimate seen_empty)
open Equator.Contact.Outer.Entry.Reveal (seen)
open StatisticalMechanics.PhaseDiagram
open Window.Ramp (truth)
open NonGaussian (betaChi)
open scoped Topology

variable {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {d : ℝ} {t : ℕ → ℝ}

theorem exterior_estimate (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hd : 0 < d) (hd' : d ≤ 1)
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ Sweep.cell) {F X : Set ℂ}
    (hF : Sweep.Window F) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) (hi : ∀ i, sites t ω F i ⊆ sites t ω X i) :
    ∃ (D E : Set (Point 2)) (b c : ℕ → Cut) (j k : ℕ), Generates D μ b ∧ Generates E μ c ∧
      ∀ᶠ i in atTop, ∀ᶠ n in atTop,
        Estimate (XY.freeState (β i)) (seen ↑(sites t ω X i)) (seen ↑(sites t ω X i \ sites t ω F i))
          (seen ↑(layer n \ sites t ω X i))
          (fun σ => (Opening.Block.Distance.sample S z a b j i σ,Opening.Block.Distance.sample S z a c k i σ)) d := by
  let A := sites t ω F
  let P := sites t ω X
  obtain ⟨D,E,s,hs,hD,hE,h₁,h₂,hR⟩ := screen_retained h ht ha' ω hω hF hX ho hFX
    (show 0 < d^2/8 by positivity)
  obtain ⟨b,c,j,k,hb,hc,h⟩ := readings hS h hd hd' hs hD hE h₁ h₂
    A (fun i => P i \ A i)
  refine ⟨D,E,b,c,j,k,hb,hc,?_⟩
  filter_upwards [h,hR] with i hi' hri
  filter_upwards [hri] with n hn
  obtain ⟨x,R,hS',hI⟩ := hn
  have hv : a i = (⟨(Real.exp (t i))⁻¹,inv_pos.mpr (Real.exp_pos _)⟩ : Spacing) :=
    Subtype.ext (ha' i)
  have hA : A i ∪ (P i \ A i) = P i := Finset.union_sdiff_of_subset (hi i)
  have hY : Disjoint (layer n \ P i) (P i) := disjoint_sdiff_self_left
  have he := hi' (layer n \ P i) (hY.mono_right (hi i)) (hY.mono_right Finset.sdiff_subset)
    x R (by rw [hv]; exact hS') (by
      unfold flat
      rw [Finset.image_sdiff (P i) (A i) Equator.Plane.Bridge.place_inj]
      exact hI)
  rw [hA] at he
  exact he

theorem ring_estimate (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hd : 0 < d) (hd' : d ≤ 1)
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ Sweep.cell) {P Q F G X : Set ℂ}
    (hP : Sweep.Window P) (hQ : Sweep.Window Q) (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hX : Sweep.Window X) (ho : IsOpen X) (hPX : closure P ⊆ X) (hXQ : Disjoint X Q)
    (hi : ∀ i, Disjoint (sites t ω P i) (sites t ω Q i)) :
    ∃ (D E : Set (Point 2)) (b c : ℕ → Cut) (j k : ℕ), Generates D μ b ∧ Generates E μ c ∧
      ∀ᶠ i in atTop,
        Estimate (XY.freeState (β i)) (seen ↑(sites t ω P i \ sites t ω F i)) ⊥
          (seen ↑(sites t ω Q i \ sites t ω G i))
          (fun σ => (Opening.Block.Distance.sample S z a b j i σ,Opening.Block.Distance.sample S z a c k i σ)) d := by
  let U (i : ℕ) := sites t ω P i \ sites t ω F i
  let V (i : ℕ) := sites t ω Q i \ sites t ω G i
  obtain ⟨D,E,s,hs,hD,hE,h₁,h₂,hR⟩ := screen_rings h ht ha' ω hω hP hQ hF hG hX ho hPX hXQ
    (show 0 < d^2/8 by positivity)
  obtain ⟨b,c,j,k,hb,hc,h⟩ := readings hS h hd hd' hs hD hE h₁ h₂ U (fun _ => ∅)
  refine ⟨D,E,b,c,j,k,hb,hc,?_⟩
  filter_upwards [h,hR] with i hi' hri
  obtain ⟨x,R,hS',hI⟩ := hri
  have hv : a i = (⟨(Real.exp (t i))⁻¹,inv_pos.mpr (Real.exp_pos _)⟩ : Spacing) :=
    Subtype.ext (ha' i)
  have hVU : Disjoint (V i) (U i) :=
    (hi i).symm.mono Finset.sdiff_subset Finset.sdiff_subset
  have he := hi' (V i) hVU (by simp) x R (by rw [hv]; exact hS') (by
    simp only [truth,flat,Finset.image_empty,Finset.empty_union]
    exact hI)
  rw [Finset.union_empty,Finset.coe_empty,seen_empty] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
