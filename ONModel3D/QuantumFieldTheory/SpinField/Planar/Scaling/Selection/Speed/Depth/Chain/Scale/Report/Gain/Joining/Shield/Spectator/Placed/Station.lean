module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Attract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Normalized

/-! Pass from the original tagged representation to the stationary field and the given physical charge without changing the available region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Precision
open Letter.Period.Magnetic (N)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ} {D : Set Item}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)
open Letter.Period.Magnetic.Initial (Admissible Represents product_tested)
open Letter.Period.Magnetic.Initial.Window (OnPoints encoded integrate encode_place emit
  stack_plain encoded_stack placed_plain)
open Stress.Multiple.Expansion.Window (Block)
variable (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ)
    {E : Interaction.Kernel 2} {b : Block}
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial (Moments reader_moments)
open Letter.Packet.Sensor (step)
variable {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Keeps hA hv θ o D R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r
open Letter.Packet.Sensor (Approaches)
open Filter
open scoped Topology
open Letter.Period.Magnetic.Report (vacuum)
open Letter.Period.Magnetic.Initial
open Recovery.Letter.Restart.Symmetry (Group3)
variable (ρ : Group3 →* Equiv.Perm A)
local notation "P" => Orbit.project (F := F) (u := u) ρ

open Letter.Packet.Field (rebase)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Letter.Packet.Field.Symmetry (Covariant)
variable {X : Table.Map F.Tone → A → Mass F u} {T : Reader A}
    (ht : S.η = θ) (ha : Visit.Advances S θ hA hu o K (Orbit.project ρ))
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) X)
    (hw₀ : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hR₀ : Tested R)

include hi hR hc hk ht ha hX hw₀ hR₀

include hμ in
theorem spectator (hr : Represents g θ Δ Y U) (hcov : Covariant ρ U)
    (hm : FirstZero.RegularLaw μ) (hs : Mobius.Table.Symmetric E)
    (hp : RepresentsCompactMoments μ E) (hb : b.compact)
    (he : Emits θ R D Δ E b) (hT : Approaches μ (fun n => (step Δ K)^[n] U) T) :
    Observes θ hA hu R D Δ μ (X S.op.base) T b.value := by
  have hY := Orbit.represented hr hcov
  have hZ : Moments μ b.value := Moments.prod _ (X := fun i ω => ω (b.tests i))
    (fun _ => Stress.Shear.Net.Law.memLp_power hm.products _)
  exact attract S hμ θ hA hu R o hv hi hR hc hk ρ ht
    (measured θ hA hu R hw₀ hY hm hs hp hb hR₀ he)
    hZ ha hY.total (Orbit.idempotent _ _) hX hT

theorem normalized {Q : FieldLaw 2} {c : Spacing}
    (hμ : Stress.ConformalLaw (normalizedLaw Q) Δ) (hg : 0 < gain Q)
    (hr : Represents g θ Δ Y (rebase Q c U)) (hcov : Covariant ρ (rebase Q c U))
    (hm : FirstZero.RegularLaw (normalizedLaw Q)) (hs : Mobius.Table.Symmetric (normalizedKernel Q))
    (hp : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q)) (hb : b.compact)
    (he : Emits θ R D Δ (normalizedKernel Q) b)
    (hT : ∃ W, T = rebase Q c W ∧
      Approaches (Q.map fun ω => c.val • ω) (fun n => (step Δ K)^[n] U) W) :
    Observes θ hA hu R D Δ (normalizedLaw Q) (X S.op.base) T b.value := by
  obtain ⟨W,rfl,hW⟩ := hT
  exact spectator S hμ θ hA hu R o hv hi hR hc hk ρ ht ha hX hw₀ hR₀
    hr hcov hm hs hp hb he (Joining.Packet.Restart.limit_rebase hg hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
