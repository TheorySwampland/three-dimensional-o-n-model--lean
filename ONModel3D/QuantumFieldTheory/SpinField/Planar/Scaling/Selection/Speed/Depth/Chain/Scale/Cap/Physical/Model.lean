module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Visit

/-! Choose stationary coordinates and a neutral column on the
realized packet. One visit tolerance pays for every truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Reference MeasureTheory Stress
open Letter Letter.Packet.Field Letter.Period
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Equator.Law (dimension)
open scoped Matrix

structure Stationary {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A) where
  inner : Low.Inner v
  outer : Low.Outer v
  rank : ℕ
  setup : Low.Setup v rank
  coordinates : StationaryCoordinates v.K setup.orthonormalBasis.toBasis
    (Center.Test.words v.estimates setup.dynamics.Q) v.q setup.dynamics.F
  neutral : Neutral setup
  reciprocal : ∀ M, ∃ H : Matrix (Fin rank) (Fin rank) (Separated.Quotient coordinates.drift M),
    Hᵀ = H ∧ H * coordinates.measured M neutral.increment =
      (coordinates.measured M neutral.increment)ᵀ * H ∧
    H.map (Separated.residue coordinates.experiment.zero) = 1

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 500000 in
theorem stationary_packet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    ∃ ε₀ > (0:ℝ), ∀ {Q : FieldLaw 2}, Q ∈ clusterLaws ν S p →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest} {ψ : RealTest}
      {ρ : Group3 →* Equiv.Perm A} {c : Spacing} {h : Tag.Fits ν ε f R e d}
      {hψ : Stair.Interior ψ}
      {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)},
      ε ≤ ε₀ → Lookup.Prepared hν hS p Q (dimension p Q) c h hψ ρ ξ θ δ τ η γ t g D m →
      ∃ v : Model Q (dimension p Q) m (A × Tag.Bits),
        Lookup.Witness hν S p c h ψ ξ τ g t D ρ v ∧ Nonempty (Stationary v) := by
  obtain ⟨ε₀,hε₀,htrial⟩ := Return.Local.Pair.physical_trials hν hS hp hw
  refine ⟨ε₀,hε₀,?_⟩
  intro Q hQ A _ _ _ _ q r n m f R e ε d ξ θ δ τ η γ t g ψ ρ c h hψ D hε hprep
  obtain ⟨v,hv,hi,he,b,⟨s⟩⟩ := hprep.realized
  obtain ⟨a⟩ := packet_coordinates s hν hS hp hQ he
  obtain ⟨w⟩ := neutral s
  have hG := (htrial s hQ (Letter.Packet.relax hv.visits hε) hi a w).1
  exact ⟨v,hv,⟨hi,he,b,s,a,w,hG⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
