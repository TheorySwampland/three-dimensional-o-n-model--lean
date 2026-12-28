module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed

/-! Choice of the local weight in the actual heated field. The
critical gap and the gap of the heated orbit can differ. Both suffice
to keep a product of two magnetic pairs below the integrability
threshold, with a single weight throughout the local hierarchy. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hr : Bond.Recovers ν hS p}

/-- All remaining thermal readings are on one original sequence
realizing the stated critical singlet and its heated law. -/
def InsertionTests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    ∀ hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0),
    ∀ (Δ d : ℝ) (hd : Bond.Detected Q Δ d), 1/2 < Δ → Δ < 3/4 → 2*Δ < d →
      d + 1/1000 < min (4*Δ) (11/4) → Ratio (Unit.T ν) u (3-d) →
      ∀ η : ℝ, ∀ hg : Strict (profile P) η,
        let κ := max Δ (3/4 - η/2)
        κ < 3/4 →
        ∃ (E : Heat.SingleBond) (he : Heat.Insertion h E) (hf : Heat.Consistent ν S p Q),
          (∀ N : ℕ, ∃ M, Heat.Insertion.Sections E (Heated.margin N) (N+1) M) ∧
          Heated.Short P Δ κ ∧
          Heated.SeparatedTrials he hf hν hS hp hr hd zero_lt_one hz hg.relative κ

theorem InsertionTests.localTests (h : InsertionTests hν hS hp hr) (ht : Current.BoundedTwist) :
    LocalTests hν hS hp hr := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν ht
  intro u Q P hw hz Δ d hd hlo _ hgap hu hratio η hy
  have hQ : Q ∈ clusterLaws ν S p :=
    ⟨_,vanishing_reciprocal hw.strict hw.pos,hw.critical.1⟩
  obtain ⟨_,hh,_,_⟩ := hg.calibrated hν hS hp hQ (hr.scales hν hp hQ hd)
  have hhi : Δ < 3/4 := by linarith only [hh,hg.gap]
  let κ := max Δ (3/4 - η/2)
  have hκ : 0 < κ := (show 0 < Δ by linarith only [hlo]).trans_le (le_max_left ..)
  have hκ' : κ < 3/4 := max_lt hhi (by linarith only [hy.gap])
  have he : 3/2 - η ≤ 2*κ := by
    linarith only [show 3/4 - η/2 ≤ κ from le_max_right ..]
  obtain ⟨E,he',hf,hc,hshort,hsep⟩ :=
    h u Q P hw hz Δ d hd hlo hhi hgap hu hratio η hy hκ'
  exact ⟨κ,hκ,he,Heated.transfer he' hf hν hS hp hr hd zero_lt_one hz hy.relative
    hκ.le (le_max_left ..) hc hshort hsep⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
