module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Geometry.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.MeshRing
import UniqueCFT.Entropy.SweepExterior

/-! Use the same fixed observation boxes for two disjoint sampled rings
by taking an empty true record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram Critical UniqueCFT.Entropy
open QFTInfra.Foundation (Point)
open Equator.Contact.Outer (sites)
open Equator.Prior.Square (below below_place place_height)
open Equator.Window.Ramp (Panel truth)
open Planar.Recovery (location)
open Planar.Recovery.Block.Unit (Rectangular)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Equator.Plane (place)
open Equator.Loop.Time.Lower.Rectangle (test_sdiff)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {S : LatticeFamily} {β : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}
    (h : Reheat.Realization S β a z μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include h ht he in
theorem screen_rings (ω : ℕ → Circle × ℂ)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) {P Q F G X : Set ℂ}
    (hP : Sweep.Window P) (hQ : Sweep.Window Q) (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hX : Sweep.Window X) (ho : IsOpen X) (hPX : closure P ⊆ X) (hXQ : Disjoint X Q)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Dpos Dneg : Set (Point 2)) (ℓ : ℝ),
      0 < ℓ ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
      (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      ∀ᶠ i in atTop,
        let N := Real.exp (t i)
        let a : Spacing := ⟨N⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
        let A := (sites t ω P i \ sites t ω F i).image place
        let B := (sites t ω Q i \ sites t ω G i).image place
        ∃ (x : ℝ) (R : Panel),
          (R.support : Set Site) ⊆ (location a ⁻¹' Dpos) ∪ (location a ⁻¹' Dneg) ∧
          cmi (Equator.Window.Ramp.White.H (XY.freeState (β i)) x) (truth B) R.read (truth A) ≤ τ := by
  obtain ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,hrep⟩ :=
    Retained.buffered_retained h ht he (hP.sdiff hF) hX ho ((closure_mono Set.sdiff_subset).trans hPX) hτ
  let e : Site × Site := (![1,0,0],0)
  have hrect : rect e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx₀ := mem_rect.mp hx 0
    change 1 ≤ x 0 ∧ x 0 ≤ 0 at hx₀
    omega
  refine ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [hrep] with i hi
  obtain ⟨V,hV,hlocal⟩ := hi (ω i) (hω i)
  have hN := Real.exp_pos (t i)
  have hNG : Disjoint (sites t ω X i) (sites t ω (Q \ G) i) := by
    refine Sweep.sites_disjoint (hX.magnify hN) ((hQ.sdiff hG).magnify hN) ?_ (ω i)
    exact Set.disjoint_image_of_injective (smul_right_injective ℂ hN.ne') (hXQ.mono_right Set.sdiff_subset)
  let B := (sites t ω (Q \ G) i).image place
  have hB : Disjoint V B := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    have hu := hV (mem_image_of_mem below hx)
    rw [below_place] at hu
    exact Finset.disjoint_left.mp hNG hu hy
  obtain ⟨x,R,hs,hc⟩ := hlocal e B ∅ hB (fun _ hx => (notMem_empty _ hx).elim)
    (by rw [hrect,empty_sdiff])
  have hA : sites t ω (P \ F) i = sites t ω P i \ sites t ω F i :=
    test_sdiff hP hF t ω i 0
  have hB : sites t ω (Q \ G) i = sites t ω Q i \ sites t ω G i :=
    test_sdiff hQ hG t ω i 0
  refine ⟨x,R,hs,?_⟩
  rw [← hA,← hB]
  simp only [truth,image_empty,empty_union] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
end
