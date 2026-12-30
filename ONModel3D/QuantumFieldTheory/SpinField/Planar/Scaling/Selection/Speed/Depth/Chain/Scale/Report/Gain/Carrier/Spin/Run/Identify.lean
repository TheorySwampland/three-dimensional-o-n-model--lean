module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Produce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Separate
import Mathlib.Tactic.Linarith

/-! The fixed-space detector and the visible renewal tests use
the same column expansion for both neighboring comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter MeasureTheory Critical Stress NonGaussian Reference Contact
open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Network.Height.Window (readings synth outer)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Selection.Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open ContinuousLinearMap (adjoint)
open Recursion (Rigid Visible testRows)
open Recursion.Hop (states evenHop evenHop_columns bandModes highRate wideRow coefficientMap wide_rigid)
open Selection.Letter.Period (StationaryCoordinates)
open Selection.Network.Height.Window (inner)
open scoped Classical Topology RealInnerProductSpace

theorem identify {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ q : ℝ} {R : Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ) (hj : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (a : Sample ν (normalizedKernel Q))
    (hΔ : 1/2 < Δ) (hR : R.val ≤ 1) (hr : 3 < q) (hlow : low Q Δ q = low Q Δ 3)
    [FiniteDimensional ℝ (low Q Δ q)] :
    ∀ᶠ m : ℕ in atTop, ∃ (hm : 8 ≤ width m), ∃ γ₀ > (0:ℝ),
    ∀ {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]
      {κ : ℝ} {c : Spacing} {r N : ℕ} (v : Model Q Δ m A) (u : Low.Setup v r),
      Low.Outer v → 0 < κ → Lower v.q κ →
      ∀ (hc : c.val ≤ R.val) (e : OrthonormalBasis I ℝ (low Q Δ q))
        (F : I → readings (chamber 0 c)) (Y : I → readings (remote 0 unit)),
        let f := synth e (Selection.Network.Height.Window.inner v.system (hc.trans hR) ∘ F)
        let g := adjoint (synth e (Selection.Network.Height.Window.outer v.system ∘ Y))
        ‖f‖ ≤ 2 → ‖g‖ ≤ 2 → ‖g.comp f-1‖ ≤ 1/4 →
        (m:ℝ)^q*‖g-(low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 →
        ∀ (D : StationaryCoordinates v.K u.orthonormalBasis.toBasis
          (Letter.Center.Test.words v.estimates u.dynamics.Q) v.q u.dynamics.F)
          (hN : D.detector.sites ⊆ box N),
        Identifies v hN (fixedMatrix v.system hj v.orthogonal hm hc e F Y)
          (Signal.initial v hm hc F) γ₀ := by
  filter_upwards [Signal.resolution hν hS hp hQ s hj ho a hΔ hR hr hlow] with m hz
  obtain ⟨hm,γ₀,hγ,hz⟩ := hz
  refine ⟨hm,γ₀,hγ,?_⟩
  intro A I _ _ _ _ _ κ c r N v u he hκ hq hc e F Y f g hf hg hclose hd D hN
  unfold Identifies
  intro L₀ hu hL γ hγ' hγ''
  have ht := hz v u he hκ hq hc e F Y hf hg hclose hd hu hL
  obtain ⟨hmv,_,hsep⟩ := ht γ hγ'.le hγ''
  obtain ⟨J,hJ⟩ := (ht (γ/2) (half_pos hγ').le ((half_lt_self hγ').le.trans hγ'')).2.1
  exact ⟨hmv,⟨J,hJ⟩,fun habs => habs.separates D hsep⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
