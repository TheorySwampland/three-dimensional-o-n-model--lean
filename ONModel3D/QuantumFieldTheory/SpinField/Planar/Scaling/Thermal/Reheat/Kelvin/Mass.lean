module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Cosine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The mass lower bound with a single family of heated dyadic
ratio measurements. The critical recovery uses the stationary
trial and the cosine readings. The other two heated measurements
are the radial and local dipole experiments. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

def Kelvin.End (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
        Kelvin.Readings (Unit.T ν) 1 u h.pos ∧
        Probe.Trial S (h.lattice hS) P η (Unit.T ν) 1 u h.pos

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : Bond.Recovers ν hS p)
    (hflow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)
    (he : Kelvin.End ν S p hS)

include hν hp hr hflow he in
theorem Input.of_kelvin (ht : LocalTests hν hS hp hr) : Input ν S p hS := by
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
  obtain ⟨ha,ht'⟩ := he u Q P h hz hn' η C hη hη' hC hg ho
  obtain ⟨Δ,d,hd,hlo,hhi,hgap,hu,_,hscale⟩ :=
    hr.joint_of_twist hν hp hb h.strict h.critical
  exact ha.response hν hS hp h (hr.tendsto_T hν hp) hz ho hg.growth hc hC' ht'
    (ht u Q P h hz Δ d hd hlo hhi hgap hu hscale η ho.strict)

include hν hp hr hflow he in
theorem positive_of_kelvin (ht : LocalTests hν hS hp hr) : Positive betaChi (Unit.T ν) m := by
  refine positive hν hS hp ?_ (Input.of_kelvin hν hS hp hr hflow he ht)
  intro u hu Q hu' hl
  obtain ⟨d,hd,hs⟩ := hr.onClusters hν hp u hu Q hu' hl
  exact ⟨d,hd.2,hs⟩

variable (hcrit : Equator.Rigid.Measured ν S p)
    (htrial : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Bond.Stationary.Trial h hS)
    (hdose : Dose.Recovery.Cosine ν S p)
    (hl : Charged ν S p)

include hν hp hcrit htrial hdose he hl

theorem positive_of_cosine : Positive betaChi (Unit.T ν) m := by
  obtain ⟨hr,hf⟩ := Dose.Recovery.cosine hν hp hcrit htrial hdose
  exact positive_of_kelvin hν hS hp hr hf he ((hl.actual hν hS hp hr hf).localTests hν hS hp hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
