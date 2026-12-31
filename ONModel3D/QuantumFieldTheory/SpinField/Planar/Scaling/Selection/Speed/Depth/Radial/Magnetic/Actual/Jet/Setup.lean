module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Identity

/-! Simultaneous aligned central rows and a calibrated series on
the whole interval. The chosen series depends only on the base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter MeasureTheory Reference Critical NonGaussian MvPowerSeries
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Coarsened)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Chain.Scale.Cap.Physical (Stationary)
open Word.Arm (Sampling)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m A}


variable {g : Filter ℕ} [g.NeBot] {w : ℕ → ℝ} {q : ℕ → Letters A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest} {η ε δ κ : ℝ}
    {R S a : ℕ → ℕ} {J : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem setup (st : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    (H : Physical.System ν v g q st.coordinates.detector ε J)
    (u : ∀ n, Sampling (fixedEigen v.system v.orthogonal 3) (n+1)) (hκ : 0 < κ)
    (hq : ∀ s i, Lower (chain q (a s) i) κ) (hh : ∀ i, Homogeneous (q i))
    (ho : (0:Site) ∉ v.K.cell) (hm : 0 < m) (hv : Lower v.q κ)
    (hr : Update.Ring.Physical ν η) (hd : δ ≤ η)
    (he : ∀ᶠ i in g, Coarsened ν v.interior κ δ (q i) (q (i+1)))
    (h : Geometry.Chosen ν v.interior ε κ J g w q H.N R S a) :
    ∃ W r Y F, Series g R v.U.letter v.interior hκ hq (fun s i => hh (a s + (i+1)))
      st.coordinates.detector H.sites h.floor u W r Y F ∧
      Ray.Aligned g (Chain.Scale.Report.layers q) st.setup.orthonormalBasis.toBasis
        st.coordinates.detector
        (fun t => subst st.coordinates.inverse (Letter.Center.Test.words v.estimates st.setup.dynamics.Q t))
        (row R F) := by
  let _ := H.finite
  have hh' (s i : ℕ) : Homogeneous (chain q (a s) i) := hh (a s + (i+1))
  have ht := steps h hh he hd
  obtain ⟨z,hz⟩ := H.start v.interior hκ hq h.floor hh' ho hm hv h.hr h.spans h.large h.windows
  obtain ⟨W,r,hw⟩ := engine hν z hh' hz
  obtain ⟨Y,F,hf⟩ := hw.series hr ht u
  exact ⟨W,r,Y,F,hf,aligned st hν hL hp hQ hr h.hr h.hs (words h H.matching.words)
    ht (middle h) hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
