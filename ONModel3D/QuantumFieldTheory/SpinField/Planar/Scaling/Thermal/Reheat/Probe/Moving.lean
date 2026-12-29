module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Window.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Menu
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! On each heated endpoint use the actual realization both to recover
the moving response and to select the angular bounds. The spectral
cutoff and the detector use precisely the same family of rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Infrared
open Infrared.Correlation (interior outer geometry)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q P Y : FieldLaw 2} {η c C Δ : ℝ}

theorem exclude_of_panel (hS : IsRawField S) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (hl : AxisLimit ν S p (Unit.T ν) 1 u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C) (hL : Laws S P η)
    (hw : ∀ Y ∈ Infrared.cluster P (profile P), ∀ {b : ℕ → Length.Band} {a z : ℕ → Spacing},
      Realization S b a z Y → Panel.Step (fun i => XY.freeState (b i)) a)
    (hf : ∃ᶠ r in atTop, Heat.Source ν 1 u P (profile P) interior outer r) : False := by
  obtain ⟨D,hD,M,hM,ha⟩ := Infrared.Magnify.ready Current.bounded_twist h hS hT zero_lt_one
  refine exclude_of_recovery hS h hT hz hl ho hg hc hL ?_ hf
  intro K n hK _ Y hY
  obtain ⟨ε,hε,hq⟩ := hL
  obtain ⟨hm,hs,h₁,h₂,_,hconf⟩ := hq Y hY
  have hlo : 1/2 < axisDimension Y := by linarith only [hε,h₁]
  have hu : axisDimension Y ≤ 3/4 := by linarith only [hε,h₂]
  refine Moving.Window.End.recovers hS h hT zero_le_one hz hl ho hg hc hC hm hs hlo hu hconf
    geometry.inside geometry.inner hD hM hK ha ?_ ?_
  · intro b a z hr
    refine Moving.menu hS hr hs hg ho.strict.gap hc hC ?_
    intro j _ R
    have he := Moving.scale hr hS hs (Moving.beat j)
    exact Panel.step he hg (hw Y hY he) R
  intro A x hx z hz
  have hgeom := Infrared.Sphere.geometry hS hm hs (by linarith only [hlo]) hconf
  obtain ⟨_,_,_,hr⟩ := hm
  exact Moving.Seed.root hx (Moving.Kernel.profile hr hS hs hgeom hlo) hu hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
