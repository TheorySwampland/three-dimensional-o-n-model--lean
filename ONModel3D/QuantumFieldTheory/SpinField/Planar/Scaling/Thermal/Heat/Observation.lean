module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Density

/-! Construct the measured dipole and its one-sided bound from a
fixed-dose magnetic family and separated heat-bond observations.
The exponent is determined by the critical cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor

open Critical Collision Filter MeasureTheory Set NonGaussian
open QFTInfra.Foundation (Point)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t Δ e : ℝ} {P Q : FieldLaw 2}

/-- Two external legs and a separated heat reading. No law at a
different dose is part of the data. -/
structure Observation (h : HeatedLimit ν S p (Unit.T ν) t u Q P) where
  pair : Kernel.Position
  z : Point 2
  distinct : pair.1 ≠ pair.2
  inside : z ∈ off pair
  moving : Moving h pair

variable {h : HeatedLimit ν S p (Unit.T ν) t u Q P}

def Observation.data (x : Observation h) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0)) :
    DipoleData h where
  U := (hf.scaled_family hν hS hp hT hr hd ht h hz).choose
  zero := (hf.scaled_family hν hS hp hT hr hd ht h hz).choose_spec.1
  field w hw := ((hf.scaled_family hν hS hp hT hr hd ht h hz).choose_spec.2.1 w hw).heated
  pair := x.pair
  separated := x.distinct
  y := 3-e
  a := 2*Δ
  exponent := by
    have he := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith
  weight := by linarith [(hd.interval hν hS h.critical).1]
  change s hs := (hf.scaled_family hν hS hp hT hr hd ht h hz).choose_spec.2.2
    s hs.1 _ (sub_ne_zero.mpr x.distinct)
  region := off x.pair
  z := x.z
  density := density h x.pair
  domain := opened _
  full := full _
  inside := x.inside
  continuous := x.moving.continuous
  bond w hw v hv j := x.moving.fixed (x := (w,v)) ⟨hw,hv⟩ j

variable
    (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))

include hf hν hS hp hT hr hd ht hz in
theorem total (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hg : Relative (profile P)) :
    ∃ C > (0:ℝ), ∀ d : Kernel.Position, d.1 ≠ d.2 → Moving h d →
      Integrable (density h d 0) ∧ (∫ z, density h d 0 z) ≤ C := by
  obtain ⟨K,hK,hk⟩ := DipoleData.total (h := h) hν hS hp hT ht hg
  have hy : 0 < 3-e := by
    have he := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith
  refine ⟨K/(3*t*(3-e)),by positivity,fun d hsep hm => ?_⟩
  obtain ⟨z,hz'⟩ := (full d).exists
  let x : Observation h := ⟨d,z,hsep,hz',hm⟩
  exact hk (x.data hf hν hS hp hT hr hd ht hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor
