module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Aperture

/-! Use the two tolerances of the selected experiment, with one lower bound on the wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Fixed

open Critical Filter MeasureTheory NonGaussian
open TreeJet.Thick (Twin aperture)
open TreeJet.Transfer (ring)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem twin (hν : IsFreeBoundaryState betaChi ν) :
    ∃ t n₀ : ℕ, 0 < t ∧ ∀ᶠ j : ℕ in atTop, Twin ν (aperture hν).choose t n₀ j := by
  obtain ⟨t,n₀,ht,h⟩ := (aperture hν).choose_spec.2
  exact ⟨t,n₀,ht,h.mono fun _ hj => hj.thick⟩

theorem threshold (hν : IsFreeBoundaryState betaChi ν) :
    ∃ t n₀ k : ℕ, 0 < t ∧ ∀ N ≥ k, t ≤ N ∧ ∀ᶠ j : ℕ in atTop,
      Relative.Resolution ν j N n₀ (ring hν).choose ∧ Twin ν (aperture hν).choose t n₀ j := by
  obtain ⟨k,n₀,_,hr⟩ := resolution hν
  obtain ⟨t,r₀,ht,ha⟩ := twin hν
  refine ⟨t,max n₀ r₀,max k t,ht,fun N hN => ⟨(le_max_right ..).trans hN,?_⟩⟩
  filter_upwards [hr N ((le_max_left ..).trans hN),ha] with j hj hj'
  constructor
  · intro A _ _ _ _ m L K hc P Q hR hm hs d n p h h₁ h₂ I _ V hv
    exact hj hc P Q hR hm hs h h₁ ((le_max_left ..).trans h₂) hv
  · intro A _ _ _ L H P u o r hK hp hn
    exact hj' P u o hK hp ((le_max_right ..).trans hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Fixed
end
