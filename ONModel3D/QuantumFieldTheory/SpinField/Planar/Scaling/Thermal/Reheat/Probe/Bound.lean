module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Conflict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Rank
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Cutoff

/-! Only the two-column lattice experiment remains in the infrared
lower estimate. The angular coefficient may depend on the depth, and
there is no reflected comparison or fixed common spectral interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

open Infrared (Dipole Row)
open Infrared.Correlation (interior outer geometry)

def Measurements (L : ℕ → Row) (P : FieldLaw 2) : Prop :=
  ∃ γ > (0:ℝ), ∀ Y ∈ Infrared.cluster P (profile P),
    Infrared.Minor.Resolution L P (profile P) interior outer Y (energy Y) (energy Y + γ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ}

theorem exclude (hS : IsRawField S) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (hl : AxisLimit ν S p (Unit.T ν) 1 u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hL : Laws S P η)
    (hm : Measurements (h.lattice hS) P)
    (hf : ∃ᶠ r in atTop, Heat.Source ν 1 u P (profile P) interior outer r) : False := by
  have ht := Current.bounded_twist
  obtain ⟨K,hK,hcut⟩ := Infrared.Arm.cutoff_of_axis ht hS h hT zero_le_one hz hl ho hg hc
  obtain ⟨U,hU,M,hM,hready⟩ := Infrared.Magnify.ready ht h hS hT zero_lt_one
  obtain ⟨D,hD,hi,hw⟩ := Infrared.Minor.comparison h hS hT zero_lt_one ht
    geometry.inner geometry.inside geometry.outer geometry.distant ho
  obtain ⟨γ,hγ,hr⟩ := hm
  let g := min γ (1/1000)
  have hg' : 0 < g := lt_min hγ (by norm_num)
  refine conflict hS ho hL hg' hD hi.wall_bound hw (fun Y hY => ?_) hf
  obtain ⟨h₁,α,hα,a,ha,hr'⟩ := hL.endpoint hS hY
  have hgap : energy Y + g < 4 * axisDimension Y :=
    (add_le_add_right (min_le_right ..) _).trans_lt (lt_min_iff.mp h₁).1
  have hm' := (hr Y hY).weaken (add_le_add_right (show g ≤ γ from min_le_left ..) _)
  exact hm'.detect ho hY (hL.scales hY) h.heated geometry.inside hr' hα ha
    (zero_lt_one.trans_le hD) hi (fun r hr s hs => ⟨(hw r hr s hs).1,(hw r hr s hs).2.1⟩)
    hU hM hready hK hcut hgap

theorem of_rank (hS : IsRawField S) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ho : Orbit P (profile P) η)
    {γ : ℝ} (hγ : 0 < γ)
    (hm : Infrared.Mode.Rank (h.lattice hS) P (profile P) energy interior outer γ) :
    Measurements (h.lattice hS) P := by
  obtain ⟨_,_,hi⟩ := h.initial hS hT zero_lt_one geometry.inner geometry.inside ho
  exact ⟨γ,hγ,fun _ hY => Infrared.Minor.of_rank hm hγ hi hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
end
