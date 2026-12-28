module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed

/-! A criterion for a strictly positive scaled mass from the
microscopic and endpoint tests, together with local estimates on
the fixed-dose realization. It uses one centered heat kernel for
all the finite directional tests and all the magnetic windows. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- Local inputs on a hypothetical sequence of vanishing scaled mass.
The weight of the local magnetic classes may depend on this sequence.
Both gaps and the physical change of unit are available to the tests. -/
def Actual (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest) :
    Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    ∀ Δ d : ℝ, Bond.Detected Q Δ d → 1/2 < Δ → Δ < 3/4 → 2*Δ < d →
      d + 1/1000 < min (4*Δ) (11/4) → Ratio (Unit.T ν) u (3-d) →
      ∀ η : ℝ, Strict (profile P) η →
        Heat.Consistent ν S p Q ∧ Heated.Expansion P Δ ∧
        ∃ E : Heat.SingleBond, Heat.Insertion h E ∧
          (∀ N : ℕ, ∃ M, Heated.Direction.Tests E N M) ∧
          ∃ κ ∈ Ico (max Δ (3/4-η/2)) (3/4), Heated.Measured h E κ

theorem Actual.localTests (h : Actual ν S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) :
    LocalTests hν hS hp hr := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  intro u Q P hw hz Δ d hd hlo _ hgap hu hratio η hy
  have hQ : Q ∈ clusterLaws ν S p :=
    ⟨_,vanishing_reciprocal hw.strict hw.pos,hw.critical.1⟩
  obtain ⟨_,hh,_,_⟩ := hg.calibrated hν hS hp hQ (hr.scales hν hp hQ hd)
  have hhi : Δ < 3/4 := by linarith only [hh,hg.gap]
  obtain ⟨hf,hex,E,he,hdir,κ,hκ,hm⟩ := h u Q P hw hz Δ d hd hlo hhi hgap hu hratio η hy
  obtain ⟨hΔ,hη⟩ := max_le_iff.mp hκ.1
  have hp' : 0 < Δ := by linarith only [hlo]
  exact ⟨κ,hp'.trans_le hΔ,by linarith only [hη],
    hm.dipoles he hf hν hS hp hr hd zero_lt_one hz hy hp' (by linarith only [hhi]) hΔ hdir hex⟩

variable {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ} {B K H E r : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p)
    (hflow : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)
    (hf : Dose.Fourth.Physical ν S p)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hang : AngularTests S (secant (quotient e) Z))
    (hends : EndpointTests ν S p hS) (hlocal : Actual ν S p)

include hν hp hr hplane ha hang hends hlocal

include hflow in
theorem Input.of_flow : Input ν S p hS :=
  of_transport hν hS hp hr Current.bounded_twist hflow hplane ha hang hends
    (hlocal.localTests hν hS hp hr)

include hflow in
theorem positive_of_flow : Positive betaChi (Unit.T ν) m :=
  positive_of_transport hν hS hp hr Current.bounded_twist hflow hplane ha hang hends
    (hlocal.localTests hν hS hp hr)

include hf

theorem Input.of_actual : Input ν S p hS :=
  of_standard hν hS hp hr Current.bounded_twist hf hplane ha hang hends
    (hlocal.localTests hν hS hp hr)

theorem positive_of_actual : Positive betaChi (Unit.T ν) m :=
  positive_of_standard hν hS hp hr Current.bounded_twist hf hplane ha hang hends
    (hlocal.localTests hν hS hp hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
