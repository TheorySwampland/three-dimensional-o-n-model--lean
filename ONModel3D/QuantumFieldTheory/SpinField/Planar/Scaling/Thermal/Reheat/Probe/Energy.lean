module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Result

/-! Use the actual magnetic two-leg floor and a single fixed pair of
windows. The radial width and coefficient are chosen separately at each
infrared endpoint, while the four-arm margin is uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

open Infrared (Dipole Row)
open Infrared.Correlation (interior outer budget)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ}
  {Q P Y : FieldLaw 2} {η c C Δ : ℝ}

def energy (Y : FieldLaw 2) := Infrared.Channel.bottom (componentKernel Y) (axisDimension Y)

theorem laws (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ha : Kelvin.Readings T q u h.pos) : Laws S P η := by
  have hf (Y) (hY : Y ∈ Infrared.cluster P (profile P)) :=
    ha.conformal hS h hT hq hz hl ho hg hc hC hY
  obtain ⟨ε,hε,hw⟩ := ho.dimension_margin fun Y hY => ⟨_,(hf Y hY).1⟩
  refine ⟨ε,hε,fun Y hY => ?_⟩
  obtain ⟨hs,_,_,hm⟩ := hf Y hY
  obtain ⟨h₁,h₂⟩ := hw Y hY _ hs
  exact ⟨ho.cluster_subset hS h hT hq hz hl hg hc hY,hs,h₁,h₂,(ho.cluster_strict hY).2,hm⟩

theorem Laws.scales (h : Laws S P η) (hY : Y ∈ Infrared.cluster P (profile P)) :
    Scales Y (axisDimension Y) := by
  obtain ⟨_,_,hs⟩ := h
  exact (hs Y hY).2.1

theorem Laws.endpoint (h : Laws S P η) (hS : IsRawField S)
    (hY : Y ∈ Infrared.cluster P (profile P)) :
    energy Y + 1/1000 < min (4*axisDimension Y) (11/4) ∧
    ∃ α > (0:ℝ), ∃ a > (0:ℝ), Infrared.Radial Y interior outer (axisDimension Y)
      (energy Y) α a 1 (budget outer interior) := by
  obtain ⟨ε,hε,hY'⟩ := h
  obtain ⟨hm,hs,h₁,h₂,_,hf⟩ := hY' _ hY
  have hl : 1/2 < axisDimension Y := by linarith only [hε,h₁]
  have hu : axisDimension Y ≤ 3/4 := by linarith only [hε,h₂]
  obtain ⟨α,hα,ha,hr⟩ := Infrared.Correlation.measured hS hm hs hl hu hf
  exact ⟨(Infrared.Channel.bounds hS hm hs hl hu hf).2,α,hα,_,ha,hr⟩

theorem Laws.radial (h : Laws S P η) (hS : IsRawField S)
    (ho : Orbit P (profile P) η) (Y) (hY : Y ∈ Infrared.cluster P (profile P))
    (Δ) (hΔ : Scales Y Δ) :
    ∃ α > (0:ℝ), ∃ a > (0:ℝ), Infrared.Radial Y interior outer Δ
      (energy Y) α a 1 (budget outer interior) := by
  rw [← ho.axisDimension_eq hY hΔ]
  exact (h.endpoint hS hY).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
end
