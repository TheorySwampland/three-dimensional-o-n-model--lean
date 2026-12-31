module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Extract
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Dyadic
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Endpoint

/-! The peak cannot coexist with a calibrated detector and two distinct
inner coefficients. All lattice estimates are assumed on the original
rows. The proof chooses the separated limits and their derivatives. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold

open Filter PhaseDiagram Synchronous Projection Determinant Direction
open QuantumFieldTheory.SpinField Planar.Scaling.Thermal

variable {β ρ B U : ℝ} {F : ℕ → Frame} {s n J k u : ℕ → ℕ}
  {X : ℕ → Reading} {A : ℕ → ℝ}

theorem Pairing.Inner.reindex {d : Fin 3} {o : Bool} {c : ℝ}
    (h : Pairing.Inner β s n X k d o c) (hu : Tendsto u atTop atTop) :
    Pairing.Inner β (s ∘ u) (n ∘ u) (X ∘ u) k d o c := by
  filter_upwards [h] with t ht p hp a
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp (ht p hp a) ε hε)] with j hj
  exact hu.eventually hj

namespace Contradiction

theorem impossible [NonGaussian.IsBoundaryPhase β]
    (hν : Detect.Row β (XY.freeState β)) (hg : AxialPower β)
    (hd : Small.Density β) (ha : Small.Arm β)
    (h : Input β F s n J X ρ B)
    (hi : Orbit.Inside (dyadic (XY.freeState β) s X) n U k A)
    (he : ∀ d, ∃ b c, b ≠ c ∧ Pairing.Inner β s n X k d false c ∧
      Pairing.Inner β s n X k d true b) : False := by
  obtain ⟨u,hu,m,l,f,g,hl,hm,hr⟩ := h.extract hν hg
  have h' := h.reindex hu.tendsto_atTop
  have hc := h'.local hν
  have hv := h'.signal.vanishing hν.pos.le h'.gap h'.grow h'.peak h'.centered h'.move
  refine Fixed.impossible (Small.positive hd h'.scale hl.ordinary) hm hr
    (Small.small ha hd h'.scale hc hl.ordinary hl.remote) ?_
    (local_identity h'.scale hg hl hv hc) (h'.calibrated.window hl.remote)
  intro x z hxz d
  obtain ⟨b,c,hbc,h₀,h₁⟩ := he d
  exact Pairing.dyadic_fixed hν hg h'.scale h'.shifted h'.drift.remote hl hxz
    (hm x z hxz) (hr x z hxz) h'.peak (hi.reindex hu.tendsto_atTop) hbc
    (h₀.reindex hu.tendsto_atTop) (h₁.reindex hu.tendsto_atTop)

theorem at_chi (hd : Small.Density NonGaussian.betaChi)
    (h : Input NonGaussian.betaChi F s n J X ρ B)
    (hi : Orbit.Inside (dyadic (XY.freeState NonGaussian.betaChi) s X) n U k A)
    (he : ∀ d, ∃ b c, b ≠ c ∧ Pairing.Inner NonGaussian.betaChi s n X k d false c ∧
      Pairing.Inner NonGaussian.betaChi s n X k d true b) : False :=
  impossible Moment.Leg.critical axial_power hd Small.endpoint_arm h hi he

end Contradiction
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold
