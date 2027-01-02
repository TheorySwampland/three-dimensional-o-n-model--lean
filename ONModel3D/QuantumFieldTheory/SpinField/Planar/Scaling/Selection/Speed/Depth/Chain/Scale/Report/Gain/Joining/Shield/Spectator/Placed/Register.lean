module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Observe

/-! The genuine attracting branch admits exterior observations in any finite collection of separated slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Precision
open Network Network.Flow Finset Reference Critical
open Slot (Mass)
open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Report (Step vacuum)
open Letter.Period.Magnetic.Recovery
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical
variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ : ℝ} {m : ℕ} {θ : Wide}
    {S : Step F u Δ σ m A Θ} {K : Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A} {o : F.Tables}
    {Y : A → Mass F u} {X : Table.Map F.Tone → A → Mass F u}
    (ht : S.η = θ)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open Letter.Packet.Sensor (Approaches step)
variable {Q : FieldLaw 2} {c : Spacing}
    {T U : Reader A} {q : ℝ} {g : Letter.Period.Magnetic.Initial.Layout F u q}
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ha : Visit.Advances S θ S.protect S.region.small o K (Orbit.project ρ))
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) X)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hr : Represents g θ Δ Y (rebase Q c U)) (hcov : Covariant ρ (rebase Q c U))
    (hT : ∃ W, T = rebase Q c W ∧
      Approaches (Q.map fun ω => c.val • ω) (fun j => (step Δ K)^[j] U) W)

open Stress.Multiple.Expansion.Window (Block)

def Registers (Δ : ℝ) (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (o : F.Tables) (μ : FieldLaw 2) (E : Interaction.Kernel 2)
    (Y : A → Mass F u) (T : Reader A) :=
  ∀ (D : Set Item) (v : ℝ) (hv : v < 1/2) (R : Mass F v →L[ℝ] ℝ),
    Tested R → Keeps hA hv θ o D R → ∀ b : Block, b.compact →
      Emits θ R D Δ E b → Observes θ hA hu R D Δ μ Y T b.value

include ht s hc hk hi ha hX hw hr hcov hT

theorem observe :
    Registers Δ θ S.protect S.region.small o (normalizedLaw Q)
      (normalizedKernel Q) (X S.op.base) T := by
  intro D v hv R hR₀ hR b hb he
  exact normalized S θ S.protect S.region.small R o hv hi hR hc hk ρ ht ha hX hw hR₀
    s.normalized s.positive hr hcov s.regular (Mobius.Table.symmetric s.geometry.conformal)
    s.moments hb he hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
