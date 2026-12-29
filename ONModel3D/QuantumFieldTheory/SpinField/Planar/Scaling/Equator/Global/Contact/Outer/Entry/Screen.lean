module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Retained
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.MeshReport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! The retained report has common physical observation boxes along
the physical sequence and all sufficiently large planar boxes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter Finset StatisticalMechanics Critical UniqueCFT.Entropy
open QFTInfra.Foundation (Point)
open Loop.Time.Lower.Rectangle (buffered_retained)
open NonGaussian (betaChi boxSum)
open Plane (place layer)
open Prior.Square (below below_place)
open Window.Ramp (Panel truth)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block.Unit (Rectangular)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

/-- The screened exterior is the finite plane box with the outer window removed. -/
theorem screen_retained {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (ω : ℕ → Circle × ℂ)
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
          cmi (Window.Ramp.White.H ν x) (truth B) (truth Z ∪ R.read) (truth A) ≤ τ := by
  obtain ⟨J,_,hr⟩ := buffered_retained hν hF hX ho hFX hτ
  obtain ⟨Dpos,Dneg,ℓ,_,hℓ,_,hpos,hneg,hgapPos,hgapNeg,hrep⟩ := hr J le_rfl
  refine ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually hrep] with i hi
  filter_upwards [Plane.Limit.eventually_layer (sites t ω X i)] with n hn
  let e : Site × Site := (![0,-(n:ℤ),-(n:ℤ)],![0,n,n])
  have he : rect e = (layer n).image place := Loop.Time.Lower.Rectangle.layer_rect n
  have hS : (sites t ω X i).image place ⊆ rect e := by
    rw [he]
    exact image_subset_image hn
  have hp (x : Site) (hx : x ∈ rect e) : place (below x) = x := by
    rw [he] at hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [below_place]
  obtain ⟨_,_,R,_,hs,hc⟩ := hi (Real.exp_pos _) (ω i) (hω i) e
    (sites t ω X i) (layer n) Subset.rfl hS hp
  exact ⟨boxSum ν ⌊Real.exp (t i)/(J:ℝ)⌋₊,R,hs,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
