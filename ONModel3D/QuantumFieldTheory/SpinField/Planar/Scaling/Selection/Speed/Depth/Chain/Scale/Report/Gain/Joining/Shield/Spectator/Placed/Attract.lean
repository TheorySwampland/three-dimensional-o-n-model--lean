module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Transfer

/-! The base branch and its field reader have the same observable joint limit for every layout still clear of the reserved positions. -/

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

theorem measured_limit {T : ℕ → Reader A} {X : ℕ → A → Mass F u}
    (hl : ∀ l, Observes θ hA hu R D Δ μ (X l) (T l) Z)
    (ht : Tendsto X atTop (𝓝 Y)) (ha : Approaches μ T U)
    (hZ : Integrable Z μ.toMeasure) :
    Observes θ hA hu R D Δ μ Y U Z := by
  intro n L hl₀ w hw a
  have hh : Tendsto (fun l i => X l (a i)) atTop (𝓝 (fun i => Y (a i))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp ht (a i)
  have hv := ((R.continuous.comp (L.product θ hA hu).cont).tendsto _).comp hh
  exact tendsto_nhds_unique hv ((Visit.field_limit ha hZ (fun i => (hw i).preserves) a).congr
    fun l => (hl l _ _ hl₀ _ hw a).symm)

set_option maxHeartbeats 900000
include hi hR hμ hc hk

theorem iterates (ht : S.η = θ) (hy : Observes θ hA hu R D Δ μ Y U Z)
    (hZ : Moments μ Z) (ha : Visit.Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y) (l : ℕ) :
    Observes θ hA hu R D Δ μ ((S.action P S.op.base)^[l] Y) ((step Δ K)^[l] U) Z := by
  let X := fun n => (S.action P S.op.base)^[n] Y
  have hx (n : ℕ) : ∑ a, X n a = vacuum F u θ := by
    cases n with
    | zero => exact hs
    | succ n =>
      simp only [X,Function.iterate_succ_apply']
      rw [← ht]
      exact Calibration.Stationary.project_total ρ (S.update_total _ (X n))
  have hz (n : ℕ) : P (X n) = X n := by
    cases n with
    | zero => exact hp
    | succ n =>
      simp only [X,Function.iterate_succ_apply']
      exact Orbit.idempotent ρ (S.update S.op.base (X n))
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact advance S hμ θ hA hu R o hv hi hR hc hk P ht ih hZ ha (hx l) (hz l)

theorem attract {X : Table.Map F.Tone → A → Mass F u} {T : Reader A}
    (ht : S.η = θ) (hy : Observes θ hA hu R D Δ μ Y U Z)
    (hZ : Moments μ Z) (ha : Visit.Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y)
    (hX : S.Branch P Y X)
    (hT : Approaches μ (fun n => (step Δ K)^[n] U) T) :
    Observes θ hA hu R D Δ μ (X S.op.base) T Z := by
  have hx := hX.2.2.1
  exact measured_limit θ hA hu R
    (iterates S hμ θ hA hu R o hv hi hR hc hk ρ ht hy hZ ha hs hp)
    hx hT (hZ.square.integrable (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
