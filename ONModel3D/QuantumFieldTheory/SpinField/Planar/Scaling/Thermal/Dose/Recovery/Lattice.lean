module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Lattice

/-! One set of critical inputs for the thermal direction and the
two original transport estimates. The Ward tests and radial
measurements may be chosen separately at each cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Bond.Stationary (Trial)

variable (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (ht : Current.BoundedTwist)
    (ha : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Trial h hS)
    (hb : Plane ν S p (fun e d => d ≤ e))
include hν hp hw ht ha hb

theorem joint : Bond.Recovers ν hS p ∧ ∃ k C, 0 < C ∧ Transport.Flow ν k C := by
  have hr := (Bond.Stationary.observed hν hp hw ha).recovers hν hp ht
  exact ⟨hr,transport hν hp hr ht hb⟩

theorem prediction (M K : ℕ) (hK : 1 ≤ K) :
    ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Prediction.Local ν (Unit.T ν) M R K k (11/4) H := by
  obtain ⟨hr,_,_,hc,hf⟩ := joint hν hp hw ht ha hb
  exact hr.local_prediction hν hp ht hc hf M K hK

theorem heated {q : ℝ} {P : FieldLaw 2} (hq : 0 ≤ q)
    (hrow : HeatedLimit ν S p (Unit.T ν) q u Q P) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S p (Unit.T ν) q (u i) (hrow.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ D : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < D := by
  obtain ⟨hr,_,_,hc,hf⟩ := joint hν hp hw ht ha hb
  obtain ⟨Δ,_,hd,_,hu,_⟩ := hr.joint hν hp hrow.strict hrow.critical
  have hQ : Q ∈ clusterLaws ν S p :=
    ⟨_,vanishing_reciprocal hrow.strict hrow.pos,hrow.critical.1⟩
  obtain ⟨V,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner ht
  exact Induction.actual hν hS hp (hr.onClusters hν hp) (fun _ he => he.2)
    hV (eventually_atTop.mpr ⟨2,hv⟩)
    (.of_forall fun j => hr.local_prediction hν hp ht hc hf j 12 (by decide))
    hq hrow (hr.scales hν hp hQ hd) (by linarith only [hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
