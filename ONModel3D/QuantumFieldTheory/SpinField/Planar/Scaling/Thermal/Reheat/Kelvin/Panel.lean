module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A single moving two-dipole comparison excludes the vanishing rate.
It uses the fixed angular experiment and the same heated rows on which
the local heat tests and endpoint inversion are measured. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Infrared.Correlation (interior outer geometry)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ}

theorem Probe.trial_of_panel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ Y ∈ Infrared.cluster P (profile P), ∀ {b : ℕ → Length.Band} {a z : ℕ → Spacing},
      Realization S b a z Y → Infrared.Panel.Step (fun i => XY.freeState (b i)) a)
    (hf : ∃ d > (0:ℝ), 3/2 - η ≤ 2*d ∧
      Heat.DipoleTests h hν hS hp hT zero_lt_one ho.strict.relative d) :
    Probe.Trial S (h.lattice hS) P η (Unit.T ν) 1 u h.pos := by
  intro hL
  exfalso
  have hl := axis_limit hν hS hp h hT zero_le_one
  obtain ⟨d,hd,hle,htest⟩ := hf
  have hi : Heat.Separated interior :=
    ⟨geometry.inner.1.1,geometry.inner.2.1,geometry.apart_inner⟩
  have hA : Heat.Separated outer :=
    ⟨geometry.outer.1.1,geometry.outer.2.1,geometry.apart_outer⟩
  refine Probe.exclude_of_panel hS h hT hz hl ho hg hc hC hL hw ?_
  apply (Heat.measured hν hS hp h hT zero_le_one hz ho.strict hd hle htest.fixedOrder
    geometry.inside hi geometry.distant.outside hA).frequently.mono
  rintro s ⟨hs,Δ,hΔ,hb,hm⟩
  exact Heat.source_of_tests hν hS hp h hT zero_le_one hz ho.strict geometry.inside geometry.inner
    geometry.apart_inner geometry.distant.outside hA hs hΔ hb hm

theorem Kelvin.End.of_panel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (ht : LocalTests hν hS hp hr)
    (hw : ∀ {Y : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing},
      Realization S b a z Y → Infrared.Panel.Step (fun i => XY.freeState (b i)) a)
    (he : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (_h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
        ∀ Y ∈ Infrared.cluster P (profile P),
          ∃ Δ, Scales Y Δ ∧ Conformal (componentKernel Y) Δ) : Kelvin.End ν S p hS := by
  intro u Q P h hz hn η C hη hη' hC hg ho
  have hT := hr.tendsto_T hν hp
  have hC' := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hC'
  have hl := axis_limit hν hS hp h hT zero_le_one
  refine ⟨(Kelvin.readings_iff hS h hT zero_le_one hz hl ho hg.growth hc hC').mpr
    (he u Q P h hz hn η C hη hη' hC hg ho),?_⟩
  obtain ⟨Δ,d,hd,hlo,hhi,hgap,hu,_,hscale⟩ :=
    hr.joint_of_twist hν hp Current.bounded_twist h.strict h.critical
  exact Probe.trial_of_panel hν hS hp h hT hz ho hg.growth hc hC' (fun _ _ => hw)
    (ht u Q P h hz Δ d hd hlo hhi hgap hu hscale η ho.strict)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
