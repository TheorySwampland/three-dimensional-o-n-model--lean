module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Bulk.Result
import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Result
import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Ordered
import ONModel3D.StatisticalMechanics.Cylinder.Refinement.Assembly
import Mathlib.Tactic

/-! The low spectrum of the ordered three-dimensional spin model on a
cylinder. The field exponents work simultaneously for all fixed integral
aspect ratios, including the cube and each two-layer observation. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

/-- At every fixed ordered point, the bulk stiffness determines the
rotation shift of the transverse oscillator spectrum. -/
theorem oscillator_spectrum (N : ℕ+) (hN : 2 ≤ N.val)
    (β : ℝ) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) :
    ∃ (ρ : ℝ) (lead : ℕ+ → ℝ),
      IsBulkStiffness N β ρ ∧ HasOscillatorSpectrum N β ρ lead := by
  obtain ⟨ρ,A,hbulk,h⟩ := Bulk.exists_measured N hN β hβ hm
  have hρ := h.onset.mpr hm
  obtain ⟨hA,hrel⟩ := h.product hm
  let d : ℝ := 1/2000
  let δ := d/512
  have hd : 0 < d := by norm_num [d]
  have hd' : d < 1/1000 := by norm_num [d]
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ < 1/32 := by norm_num [δ,d]
  have ha : δ < d/16/16 := by norm_num [δ,d]
  have hs := Propagate.ordered hN hβ hm h hd hd' hδ (by norm_num [δ,d])
  have ht := High.tail hN hβ hm hρ hm hδ hu
  refine ⟨ρ,fun L => Vacuum.lead N L β,hbulk,?_⟩
  refine (Assembly.of_power_bounds hN hβ hm h hδ ha (by norm_num [d])
    (Radial.control hN hβ hm) hs ht ?_).2
  intro r R M _ hr hrR hM
  exact Orientation.tilted hN hβ hρ hm hA hrel hδ hu ha (hs M).1 hr (hr.trans_le hrR) hM

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
