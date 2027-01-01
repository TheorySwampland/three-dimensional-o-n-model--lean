module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Limit

/-! Iterate the signed symmetry projection and the physical
letter update together, preserving the vacuum and all finite
exterior readings at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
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
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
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

include hi hR hμ hc hk

theorem iterates (ht : S.η = θ) (hy : Measures θ hA hu R Δ μ Y U Z)
    (hZ : Moments μ Z) (ha : Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y) (l : ℕ) :
    Measures θ hA hu R Δ μ ((S.action P S.op.base)^[l] Y) ((step Δ K)^[l] U) Z := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
