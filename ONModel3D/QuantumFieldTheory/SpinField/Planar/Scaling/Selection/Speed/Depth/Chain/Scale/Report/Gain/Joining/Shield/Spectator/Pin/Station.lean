module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Register

/-! Carry every separated mixed reading through the same stationary branch of the actual high trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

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
      Letter.Packet.Sensor.Approaches (Q.map fun ω => c.val • ω) (fun j => (Letter.Packet.Sensor.step Δ K)^[j] U) W)

open Stress.Multiple.Expansion.Window (Block)

open Placed (Keeps Observes)
open QFTInfra.Foundation (Point)

def Registers (Δ : ℝ) (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (o : F.Tables) (μ : FieldLaw 2) (Y : A → Mass F u) (T : Reader A) :=
  ∀ (V : Finset Site) (N : ℕ) (r : ℝ) (O : Set (Point 2)) (H : Mobius.Table → ℝ)
    (Z : Field 2 → ℝ) (v : ℝ) (hv : v < 1/2) (R : Mass F v →L[ℝ] ℝ),
    Contains V r O → Reading μ O H Z → Tested R → Keeps hA hv θ o (perimeter F N r V) R →
      Prints θ R (perimeter F N r V) Δ N H →
        Observes θ hA hu R (perimeter F N r V) Δ μ Y T
          (fun ω => Z (Letter.Packet.Sensor.D Δ N ω))

include ht s hc hk hi ha hX hw hr hcov hT

theorem observe :
    Registers Δ θ S.protect S.region.small o (normalizedLaw Q) (X S.op.base) T := by
  intro V N r O H Z v hv R hO hZ hR₀ hR he
  obtain ⟨W,rfl,hW⟩ := hT
  have hY := Orbit.represented hr hcov
  exact Placed.attract S s.normalized θ S.protect S.region.small R o hv hi hR hc hk ρ ht
    (base s.normalized θ S.protect S.region.small R hw hY s.regular hR₀ he hO hZ)
    (hZ.moments.view (Letter.Packet.Sensor.preserving s.normalized N))
    ha hY.total (Orbit.idempotent _ _) hX (Joining.Packet.Restart.limit_rebase s.positive hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
