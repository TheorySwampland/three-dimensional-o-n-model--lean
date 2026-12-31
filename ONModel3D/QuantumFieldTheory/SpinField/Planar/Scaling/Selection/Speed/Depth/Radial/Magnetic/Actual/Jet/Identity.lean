module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Result

/-! Every cluster of the finite central coefficients agrees with
the specified stationary word series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Reference Critical NonGaussian MvPowerSeries
open Chain.Scale.Report.Gain.Carrier.Contact (Words)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Chain.Scale.Cap.Physical (Stationary)
open Word.Arm (Sampling)
open Update.Ring (Physical Step)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m A}


variable {l : Filter ℕ} {q : ℕ → ℕ → Letters A} {z : ℕ → ℤ → Letters A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest} {η κ r : ℝ} {N : ℕ}
    {R S : ℕ → ℕ} {Y : Fields (fixedEigen v.system v.orthogonal 3) q} {F : Laws A (fixedEigen v.system v.orthogonal 3) S} {w : Solvers q S (fixedEigen v.system v.orthogonal 3)}
    {u : ∀ n, Sampling (fixedEigen v.system v.orthogonal 3) (n+1)} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {hh : ∀ s i, Homogeneous (q s i)} {hn : ∀ s, N ≤ S s}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem aligned (st : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    (hu : Physical ν η) (hr : Tendsto R l atTop) (hs : Tendsto S l atTop)
    (hw : ∀ j, Words l (fun s => q s (Cylinder.index R j s)) v.q)
    (he : ∀ᶠ s in l, ∀ i < 2*R s, Step ν v.interior (q s i) (q s (i+1)) η)
    (hz : ∀ᶠ s in l, q s (R s) = z s 0)
    {hN : st.coordinates.detector.sites ⊆ box N}
    (h : Series l R v.U.letter v.interior hκ hq hh st.coordinates.detector hN hn u w r Y F) :
    Ray.Aligned l z st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (fun t => subst st.coordinates.inverse (Letter.Center.Test.words v.estimates st.setup.dynamics.Q t))
      (row R F) := by
  refine ⟨h.priced hz,fun n => .of_forall (fun s => h.graded s n),
    ⟨N,hN,hn,h.calibrated⟩,fun n x t => ?_⟩
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  refine Cylinder.result st hν hL hp hQ hu (hr.mono_left hU) (hs.mono_left hU)
    hκ hq hh (fun j B y => (hw j B y).mono_left hU) ?_ hN hn x
    (h.axis hU _) n t
  intro j
  filter_upwards [he.filter_mono hU,(Cylinder.inside hr j).filter_mono hU] with s he' hi
  exact he' _ hi.room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
