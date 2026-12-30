module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Lower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Cutoff
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Produce a large point reading from the conformal endpoints of a
single heated orbit. The moving probe uses the thermal white strip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat Reheat.Probe Infrared
open Infrared.Correlation (interior geometry)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ}

theorem large_of_endpoint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hend : ∀ Y ∈ Infrared.cluster P (profile P),
      Scales Y (axisDimension Y) ∧ Conformal (componentKernel Y) (axisDimension Y)) : Large P := by
  have hl := axis_limit hν hS hp h hT zero_le_one
  have hsub := ho.cluster_subset hS h hT zero_le_one hz hl hg hc
  obtain ⟨ε,hε,hmargin⟩ := ho.dimension_margin fun Y hY => ⟨_,(hend Y hY).1⟩
  have hL : Laws S P η := by
    refine ⟨ε,hε,fun Y hY => ?_⟩
    obtain ⟨hs,hconf⟩ := hend Y hY
    obtain ⟨h₁,h₂⟩ := hmargin Y hY _ hs
    exact ⟨hsub hY,hs,h₁,h₂,(ho.cluster_strict hY).2,hconf⟩
  have ht := Current.bounded_twist
  obtain ⟨K,hK,hcut⟩ := Arm.cutoff_of_axis ht hS h hT zero_le_one hz hl ho hg hc
  obtain ⟨U,hU,M,hM,hready⟩ := Magnify.ready ht h hS hT zero_lt_one
  obtain ⟨D,hD,hi,hw⟩ := Minor.comparison h hS hT zero_lt_one ht
    geometry.inner geometry.inside geometry.outer geometry.distant ho
  refine large_of_detection hν hS hp h hT hz ho hL (by norm_num : (0:ℝ)<1/1000) hD
    hi.wall_bound hw (fun Y hY => ?_)
  have hm := hsub hY
  obtain ⟨hs,hconf⟩ := hend Y hY
  obtain ⟨h₁,h₂⟩ := hmargin Y hY _ hs
  have hlo : 1/2 < axisDimension Y := by linarith only [hε,h₁]
  have hu : axisDimension Y ≤ 3/4 := by linarith only [hε,h₂]
  have hodd := Transit.full hg ho.strict.gap hc hS hm hs hlo hu hconf
  have hr : Wedge.Recovers (h.lattice hS) P (profile P) interior Y (axisDimension Y)
      (energy Y + 1/1000) K 17 := by
    refine Moving.Window.End.recovers hS h hT zero_le_one hz hl ho hg hc hC hm hs hlo hu hconf
      geometry.inside geometry.inner hU hM hK hready ?_ ?_
    · intro b a z hr
      refine Moving.menu hS hr hs hg ho.strict.gap hc hC ?_
      intro j _ R
      exact Panel.White.measured (Moving.scale hr hS hs (Moving.beat j)) R
    intro A x hx z hz
    have hgeom := Sphere.geometry hS hm hs (by linarith only [hlo]) hconf
    obtain ⟨_,_,_,hr⟩ := hm
    exact Moving.Seed.root hx (Moving.Kernel.profile hr hS hs hgeom hlo) hu hz
  exact hr.detect hS hm hs hlo hu hconf hodd le_rfl hY h.heated geometry.inside hi
    hU hM hready hK hcut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
