module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The positive mass lower bound from the heated dyadic ratio readings
and the two-column lattice experiment. The experiment contradicts the
local dipole tests at a vanishing rate, so neither a common spectral
interval nor a reflected comparison is needed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Infrared.Correlation (interior outer geometry)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- Both families of readings are taken on one heated limit and along its
original sequence. -/
def Probe.Experiment (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
        Kelvin.Readings (Unit.T ν) 1 u h.pos ∧ Probe.Measurements (h.lattice hS) P

theorem Probe.contradiction {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ha : Kelvin.Readings (Unit.T ν) 1 u h.pos)
    (hm : Probe.Measurements (h.lattice hS) P)
    (hf : ∃ d > (0:ℝ), 3/2 - η ≤ 2*d ∧
      Heat.DipoleTests h hν hS hp hT zero_lt_one ho.strict.relative d) : False := by
  have hl := axis_limit hν hS hp h hT zero_le_one
  have hL := Probe.laws hS h hT zero_le_one hz hl ho hg hc hC ha
  obtain ⟨d,hd,hle,htest⟩ := hf
  have hw := geometry
  have hi : Heat.Separated interior := ⟨hw.inner.1.1,hw.inner.2.1,hw.apart_inner⟩
  have hA : Heat.Separated outer := ⟨hw.outer.1.1,hw.outer.2.1,hw.apart_outer⟩
  refine Probe.exclude hS h hT hz hl ho hg hc hL hm ?_
  apply (Heat.measured hν hS hp h hT zero_le_one hz ho.strict hd hle htest.fixedOrder
    hw.inside hi hw.distant.outside hA).frequently.mono
  rintro s ⟨hs,Δ,hΔ,hb,hm⟩
  exact Heat.source_of_tests hν hS hp h hT zero_le_one hz ho.strict hw.inside hw.inner
    hw.apart_inner hw.distant.outside hA hs hΔ hb hm

theorem Input.of_probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p)
    (hflow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)
    (he : Probe.Experiment ν S p hS) (ht : LocalTests hν hS hp hr) : Input ν S p hS := by
  have hb := Current.bounded_twist
  obtain ⟨_,_,hU,hu⟩ := hflow
  obtain ⟨_,hv,hv'⟩ := Stress.Fixed.Construction.WallGate.cost_inner hb
  have hs := hr.onClusters hν hp
  have hf : ∀ᶠ N in atTop, Dose.Forest ν (Unit.T ν) N := by
    refine Eventually.of_forall fun N => ?_
    obtain ⟨_,hk,_,hH,hl⟩ := hr.local_prediction hν hp hb hU hu N 12 (by decide)
    exact Dose.Prediction.forest hν hS hp hs (fun _ he => he.2) hv
      (eventually_atTop.mpr ⟨2,hv'⟩) (Dose.Induction.twelve hν hS hp hs (fun _ he => he.2)
        hv (eventually_atTop.mpr ⟨2,hv'⟩) hk hH hl)
  obtain ⟨l,hl,J,M,hJ,hM,hw⟩ := Length.Remote.peaks hb
  obtain ⟨hi,hm,hn,η,C,hη,hη',hC,hg⟩ :=
    Length.data_of_prefix hb (hw.ends (by omega)) hJ.le hM (hw.sources 1) hl
  have hC' := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hC'
  have hx : Unit.OnClusters ν S p (Set.Iio (11/4)) := by
    intro u hu Q hu' hl
    obtain ⟨d,hd,hs⟩ := hs u hu Q hu' hl
    exact ⟨d,hd.2,hs⟩
  refine ⟨hb,hf,hi,hm,hn,?_⟩
  intro u Q P h hz hn' _ _
  have ho := (actual hν hS hp hx hb hf zero_le_one h hz hg.growth hη hc hC').2
  obtain ⟨ha,hm'⟩ := he u Q P h hz hn' η C hη hη' hC hg ho
  obtain ⟨Δ,d,hd,hlo,hhi,hgap,hu,_,hscale⟩ :=
    hr.joint_of_twist hν hp hb h.strict h.critical
  exact (Probe.contradiction hν hS hp h (hr.tendsto_T hν hp) hz ho hg.growth hc hC' ha hm'
    (ht u Q P h hz Δ d hd hlo hhi hgap hu hscale η ho.strict)).elim

/-- The mass keeps a positive multiple of the inverse correlation length. -/
theorem positive_of_probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p)
    (hflow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)
    (he : Probe.Experiment ν S p hS) (ht : LocalTests hν hS hp hr) :
    Positive betaChi (Unit.T ν) m := by
  refine positive hν hS hp ?_ (Input.of_probe hν hS hp hr hflow he ht)
  intro u hu Q hu' hl
  obtain ⟨d,hd,hs⟩ := hr.onClusters hν hp u hu Q hu' hl
  exact ⟨d,hd.2,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
