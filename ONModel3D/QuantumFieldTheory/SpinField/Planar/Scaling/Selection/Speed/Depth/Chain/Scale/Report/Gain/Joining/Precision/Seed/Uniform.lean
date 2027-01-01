module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Design

/-! One tolerance serves the whole family of channels and every
specified cubic frame, including a frame selected after the channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Reference
open Letter Letter.Packet.Field Letter.Period
open Annulus.Symmetry (fixedEigen)
open Selection.Return.Local.Smooth (Available)
open Equator.Law (dimension)
open Radial.Magnetic
open scoped Matrix

def CanChoose (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (ε₀ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {m r : ℕ} {v : Model Q (dimension p Q) m A} {ε : ℝ},
    Q ∈ clusterLaws ν S p → ε ≤ ε₀ → Meet.Restart.Tagged.Visits ν ε v.interior v.q →
    Low.Inner v → Low.Outer v →
    ∀ B : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3), Nonempty (Design v B)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem choose_tolerance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    ∃ ε₀ > (0:ℝ), CanChoose ν S p ε₀ := by
  obtain ⟨δ,hδ,ht⟩ := Return.Local.Pair.physical_trials hν hS hp hw
  obtain ⟨δ',hδ',hs⟩ := Return.Local.Smooth.physical hν hS hp hw
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro A _ _ _ _ Q m r v ε hQ hε hv hi he B
  obtain ⟨s,hb⟩ := Low.setup_basis (v := v) B hν hS hp hQ hi he
  obtain ⟨a⟩ := packet_coordinates s hν hS hp hQ he
  obtain ⟨w⟩ := neutral s
  have ha := hs s hQ (Letter.Packet.relax hv (hε.trans (min_le_right _ _))) hi
  obtain ⟨hg,hf⟩ := ht s hQ (Letter.Packet.relax hv (hε.trans (min_le_left _ _))) hi a w
  exact ⟨⟨s,hb,a,w,ha,hg,hf⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
