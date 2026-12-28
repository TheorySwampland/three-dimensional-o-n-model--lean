module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Direct thermal response from endpoint inversion and the two
dipole experiments. The full endpoint scaling laws have already
been obtained when the abstract trace condition is discharged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ} {G : ℝ → ℝ}

/-- The abstract trace proposition has no extra content once the
scaling law is known at every endpoint. In that direction its
equality case is unconditional, so the zero deficit suffices. -/
theorem Orbit.trace_iff (ho : Orbit P G η) :
    Trace P G ↔ ∀ Y ∈ Infrared.cluster P G, ∃ Δ, Scales Y Δ := by
  constructor
  · rintro ⟨δ,hd,ht⟩ Y hY
    obtain ⟨Δ,hs,_⟩ := ho.scales hd ht hY
    exact ⟨Δ,hs⟩
  intro hs
  refine ⟨fun _ => 0,⟨fun _ => le_rfl,⟨0,fun _ _ _ => ⟨intervalIntegrable_const,?_⟩⟩,?_⟩,
    fun Y hY _ => hs Y hY⟩
  · simp
  exact fun _ _ _ _ => ⟨le_rfl,lowerSemicontinuous_const,fun _ hh => .of_forall fun _ => hh⟩

theorem Kelvin.Readings.response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ha : Kelvin.Readings (Unit.T ν) 1 u h.pos)
    (ht : Probe.Trial S (h.lattice hS) P η (Unit.T ν) 1 u h.pos)
    (hf : ∃ d > (0:ℝ), 3/2 - η ≤ 2*d ∧
      Heat.DipoleTests h hν hS hp hT zero_lt_one ho.strict.relative d) :
    Response ν u (h.lattice hS) P (profile P) := by
  have hl := axis_limit hν hS hp h hT zero_le_one
  have he (Y) (hY : Y ∈ Infrared.cluster P (profile P)) :=
    ha.conformal hS h hT zero_le_one hz hl ho hg hc hC hY
  have hsc (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : ∃ Δ : ℝ, Scales Y Δ :=
    ⟨_,(he Y hY).1⟩
  refine ⟨ho.trace_iff.mpr hsc,?_,?_⟩
  · intro hs
    have hm := ho.cluster_subset hS h hT zero_le_one hz hl hg hc
    have hb := ht.probes hS h hT zero_lt_one hz hl ho hg hc
    have hp' := (probeTests_iff hS h hT zero_le_one hz hl ho hg hc).mp hb
    have hr := (inequalityTests_iff hS h hT zero_le_one hz hl ho hg hc).mp
      (momentTests_iff.mp hp')
    have hd := hr.channelTests hS ho hm fun Y hY _ => (he Y hY).2.2.2
    obtain ⟨F,J,L,α,γ,hw,hch,hE,hα,hv,hcmp,hγ,hrec⟩ := hd.readings ho hs
    exact ⟨F,J,hw,h.spectral_of_windows hS hT zero_lt_one Current.bounded_twist ho hsc
      hw.inner hw.inside hch hα (hv.spectrum hα ho hsc hE) hcmp hγ hrec⟩
  intro H A hw
  obtain ⟨d,hd,hle,htest⟩ := hf
  have hi : Heat.Separated H := ⟨hw.inner.1.1,hw.inner.2.1,hw.apart_inner⟩
  have hA : Heat.Separated A := ⟨hw.outer.1.1,hw.outer.2.1,hw.apart_outer⟩
  apply (Heat.measured hν hS hp h hT zero_le_one hz ho.strict hd hle htest.fixedOrder
    hw.inside hi hw.distant.outside hA).frequently.mono
  rintro s ⟨hs,Δ,hΔ,hb,hm⟩
  exact Heat.source_of_tests hν hS hp h hT zero_le_one hz ho.strict hw.inside hw.inner
    hw.apart_inner hw.distant.outside hA hs hΔ hb hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
