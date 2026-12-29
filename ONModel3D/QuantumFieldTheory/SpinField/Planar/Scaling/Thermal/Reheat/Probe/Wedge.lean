module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Detection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Cutoff

/-! A direct alternative to the angular minor experiment. Each
heated endpoint supplies its own odd charge projection and arbitrary
low-band multiplicities are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

open Infrared (Row)
open Infrared.Correlation (interior outer geometry)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ}

theorem exclude_of_recovery (hS : IsRawField S) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (hl : AxisLimit ν S p (Unit.T ν) 1 u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hL : Laws S P η)
    (hr : ∀ K n, 1 ≤ K → Infrared.Magnify.Cutoff (h.lattice hS) P (profile P) K n →
      ∀ Y ∈ Infrared.cluster P (profile P),
        Infrared.Wedge.Recovers (h.lattice hS) P (profile P) interior Y (axisDimension Y)
          (energy Y + 1/1000) K n)
    (hf : ∃ᶠ r in atTop, Heat.Source ν 1 u P (profile P) interior outer r) : False := by
  have ht := Current.bounded_twist
  obtain ⟨K,hK,hcut⟩ := Infrared.Arm.cutoff_of_axis ht hS h hT zero_le_one hz hl ho hg hc
  obtain ⟨U,hU,M,hM,hready⟩ := Infrared.Magnify.ready ht h hS hT zero_lt_one
  obtain ⟨D,hD,hi,hw⟩ := Infrared.Minor.comparison h hS hT zero_lt_one ht
    geometry.inner geometry.inside geometry.outer geometry.distant ho
  refine conflict hS ho hL (by norm_num : (0:ℝ)<1/1000) hD hi.wall_bound hw (fun Y hY => ?_) hf
  obtain ⟨δ,hδ,hq⟩ := hL
  obtain ⟨hm,hs,h₁,h₂,_,hconf⟩ := hq Y hY
  have hl' : 1/2 < axisDimension Y := by linarith only [hδ,h₁]
  have hu : axisDimension Y ≤ 3/4 := by linarith only [hδ,h₂]
  have hodd := Infrared.Transit.full hg ho.strict.gap hc hS hm hs hl' hu hconf
  exact (hr K _ hK hcut Y hY).detect hS hm hs hl' hu hconf hodd le_rfl hY h.heated
    geometry.inside hi hU hM hready hK hcut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
end
