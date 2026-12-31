module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Potential

/-! Identification of every moving central word coefficient with
the prescribed stationary experiment, in each detector direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Chain.Scale.Cap.Physical (Stationary)
open NonGaussian MvPowerSeries
open Update.Ring (Physical Step)

variable [TopologicalSpace A] [DiscreteTopology A] {ν : Collision.State}
    {L : LatticeFamily} {p : RealTest} {η κ : ℝ} {N : ℕ} {R S : ℕ → ℕ}
    {q : ℕ → ℕ → Letters A} {Y : ∀ s, Jet.Field (q s)} {F : ∀ s, Jet.Law A (S s)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem result (st : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    (hu : Physical ν η) (hr : Tendsto R U atTop) (hs : Tendsto S U atTop)
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hh : ∀ s i, Homogeneous (q s i))
    (hw : ∀ j, Words U (fun s => q s (index R j s)) v.q)
    (he : ∀ j, ∀ᶠ s in U, Step ν v.interior (q s (index R j s)) (q s (index R j s+1)) η)
    (hN : st.coordinates.detector.sites ⊆ box N) (hn : ∀ s, N ≤ S s)
    (y : Fin st.rank → ℝ)
    (ha : Jet.Axis U R v.U.letter v.interior hκ hq hh st.coordinates.detector hN hn
      (st.setup.orthonormalBasis.toBasis.equivFunL.symm y) Y F)
    (n : ℕ) (t : Letter.Pattern A) :
    Tendsto (fun i => Reverse.extend (F i n (R i)) ((Test.tests A).word t.1 t.2)) U
      (𝓝 (Chart.direction (subst st.coordinates.inverse
        (Letter.Center.Test.words v.estimates st.setup.dynamics.Q t)) (n+1) y)) := by
  let w : Data v st.coordinates.detector
      (st.setup.orthonormalBasis.toBasis.equivFunL.symm y) U :=
    ⟨R,S,N,κ,q,Y,F,hκ,hq,hh,hN,hn,hr,hs,hw,ha⟩
  obtain ⟨z⟩ := w.profile
  obtain ⟨T,_,hT⟩ := Letter.Packet.select Unit v.estimates v.screen v.homogeneous
  have hb (j : ℤ) : Bridge v U (w.base j) (w.next j) ν η :=
    ⟨w.prob j,w.next_base j,hu,he j⟩
  have ht : Station v T := ⟨Posterior.limit v hT,Posterior.potential v hT⟩
  have hsol := z.solution hb ht hT
  have hc := Axis.result st hν hL hp hQ hsol
    (Profile.calibrated st.setup.orthonormalBasis.toBasis z) t (n+1)
  rw [← hc]
  exact z.word n t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
