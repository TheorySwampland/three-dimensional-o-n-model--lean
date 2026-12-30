module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Geometry.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.MeshReport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Screen the exterior of a sampled thermal window with the retained planar
angles and a report in two fixed boxes off the plane. -/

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
open Equator.Plane (place layer)
open Equator.Loop.Time.Lower.Rectangle (plane_base layer_rect)

variable {S : LatticeFamily} {β : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}
    (h : Reheat.Realization S β a z μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include h ht he in
theorem screen_retained (ω : ℕ → Circle × ℂ)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) {F X : Set ℂ}
    (hF : Sweep.Window F) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Dpos Dneg : Set (Point 2)) (ℓ : ℝ),
      0 < ℓ ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
      (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      ∀ᶠ i in atTop, ∀ᶠ n in atTop,
        let N := Real.exp (t i)
        let a : Spacing := ⟨N⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
        let A := (sites t ω F i).image place
        let B := (layer n \ sites t ω X i).image place
        let Z := (sites t ω X i).image place \ A
        ∃ (x : ℝ) (R : Panel),
          (R.support : Set Site) ⊆ (location a ⁻¹' Dpos) ∪ (location a ⁻¹' Dneg) ∧
          cmi (Equator.Window.Ramp.White.H (XY.freeState (β i)) x) (truth B) (truth Z ∪ R.read) (truth A) ≤ τ := by
  obtain ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,hrep⟩ :=
    Retained.buffered_retained h ht he hF hX ho hFX hτ
  refine ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [hrep] with i hi
  obtain ⟨V,hV,hlocal⟩ := hi (ω i) (hω i)
  filter_upwards [Equator.Plane.Limit.eventually_layer (sites t ω X i)] with n hn
  let e : Site × Site := (![0,-(n:ℤ),-(n:ℤ)],![0,n,n])
  have he : rect e = (layer n).image place := layer_rect n
  have hS : (sites t ω X i).image place ⊆ rect e := by
    rw [he]
    exact image_subset_image hn
  have hp (x : Site) (hx : x ∈ rect e) : place (below x) = x := by
    rw [he] at hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [below_place]
  let A := sites t ω F i
  let S := sites t ω X i
  let B := layer n \ S
  have hv : V.image below ⊆ S := hV
  obtain ⟨hB,hbase⟩ := plane_base (A := A) (B := B) e hv hS hp disjoint_sdiff_self_right
  refine hlocal e (B.image place) (S.image place \ A.image place) hB ?_ hbase
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
  exact place_height z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
end
