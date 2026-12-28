module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Standard

/-! The cylinder bound pays for the thermal transport and the
growth on the heated rows. The singlet and its gap are read on the
critical realization accompanying the putative zero-mass sequence. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ} {B K H E r : ℝ}

/-- The endpoint tests use the actual heated rows. No assumption on
the thermal response of a dipole is part of these tests. -/
def EndpointTests (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
        (∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
          BlockTests (Unit.T ν) 1 u h.pos V) ∧
        ProbeTests S (h.lattice hS) P η (Unit.T ν) 1 u h.pos

/-- The heat tests may use the critical singlet, its strict interval
and the exact multiplier ratio on the same sequence. -/
def LocalTests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    ∀ Δ d : ℝ, Bond.Detected Q Δ d → 1/2 < Δ → Δ ≤ 3/4 → 2*Δ < d →
      d + 1/1000 < min (4*Δ) (11/4) → Ratio (Unit.T ν) u (3-d) →
      ∀ η : ℝ, ∀ hg : Strict (profile P) η,
        ∃ κ > (0 : ℝ), 3/2 - η ≤ 2*κ ∧
          Heat.DipoleTests h hν hS hp (hr.tendsto_T hν hp) zero_lt_one hg.relative κ

private theorem range_of_recovery (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    {hS : IsRawField S} (hr : Bond.Recovers ν hS p) :
    Unit.OnClusters ν S p (Set.Iio (11/4)) := by
  intro u hu Q hstrict hl
  obtain ⟨d,hd,hs⟩ := hr.onClusters hν hp u hu Q hstrict hl
  exact ⟨d,hd.2,hs⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (hflow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)
    (hf : Dose.Fourth.Physical ν S p)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hang : AngularTests S (secant (quotient e) Z))
    (hends : EndpointTests ν S p hS) (hlocal : LocalTests hν hS hp hr)

include hν hp hr ht hplane ha hang hends hlocal

include hflow in
theorem Input.of_transport : Input ν S p hS := by
  obtain ⟨_,_,hC,hf'⟩ := hflow
  obtain ⟨l,hl,J,M,hJ,hM,hw⟩ := Length.Remote.peaks ht
  refine of_probes hν hS hp (range_of_recovery hν hp hr) ht
    (.of_forall fun j => hr.local_prediction hν hp ht hC hf' j 12 (by decide))
    hw hJ.le hM hl hplane ha hang ?_
  intro u Q P h hz hn η F hη hη' hF hg ho
  obtain ⟨hb,hs⟩ := hends u Q P h hz hn η F hη hη' hF hg ho
  obtain ⟨Δ,d,hd,hlo,hhi,hgap,hu,_,hscale⟩ :=
    hr.joint_of_twist hν hp ht h.strict h.critical
  exact ⟨hb,hs,hlocal u Q P h hz Δ d hd hlo hhi hgap hu hscale η ho.strict⟩

include hflow in
/-- Uniform positivity on the full integer tail, in the physical
thermal unit and with the same critical field as in the probe tests. -/
theorem positive_of_transport : Positive betaChi (Unit.T ν) m :=
  positive hν hS hp (range_of_recovery hν hp hr)
    (Input.of_transport hν hS hp hr ht hflow hplane ha hang hends hlocal)

include hf

theorem Input.of_standard : Input ν S p hS :=
  of_transport hν hS hp hr ht (hf.transport hν hp hr ht) hplane ha hang hends hlocal

theorem positive_of_standard : Positive betaChi (Unit.T ν) m :=
  positive_of_transport hν hS hp hr ht (hf.transport hν hp hr ht) hplane ha hang hends hlocal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
