module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.MeshRing

/-! Screening the two sampled rings requires only the physical index. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter Finset StatisticalMechanics Critical UniqueCFT.Entropy
open QFTInfra.Foundation (Point)
open Loop.Time.Lower.Rectangle (empty_retained test_sdiff)
open NonGaussian (betaChi boxSum)
open Plane (place)
open Window.Ramp (Panel truth)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block.Unit (Rectangular)

/-- The same off-plane boxes support a report at every sufficiently fine physical scale. -/
theorem screen_rings {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (ω : ℕ → Circle × ℂ)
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
          cmi (Window.Ramp.White.H ν x) (truth B) R.read (truth A) ≤ τ := by
  obtain ⟨J,_,hr⟩ := empty_retained hν (hP.sdiff hF) (hQ.sdiff hG) hX ho
    ((closure_mono Set.sdiff_subset).trans hPX) (hXQ.mono_right Set.sdiff_subset) hτ
  obtain ⟨Dpos,Dneg,ℓ,_,hℓ,_,hpos,hneg,hgapPos,hgapNeg,hrep⟩ := hr J le_rfl
  refine ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually hrep] with i hi
  obtain ⟨_,_,_,R,_,hs,hc⟩ := hi (Real.exp_pos _) (ω i) (hω i)
  have hA : sites t ω (P \ F) i = sites t ω P i \ sites t ω F i :=
    test_sdiff hP hF t ω i 0
  have hB : sites t ω (Q \ G) i = sites t ω Q i \ sites t ω G i :=
    test_sdiff hQ hG t ω i 0
  refine ⟨boxSum ν ⌊Real.exp (t i)/(J:ℝ)⌋₊,R,hs,?_⟩
  rw [← hA,← hB]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
