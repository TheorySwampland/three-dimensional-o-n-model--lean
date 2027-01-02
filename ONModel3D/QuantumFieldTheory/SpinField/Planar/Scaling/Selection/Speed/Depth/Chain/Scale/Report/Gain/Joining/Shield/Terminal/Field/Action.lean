module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.ActionStep

/-! At a physical table the calibrated action agrees with the original update at every finite depth. Keep both the table and the field dimension fixed along this iteration. -/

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
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ d : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ d)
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
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ d (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r
open Letter.Period.Magnetic.Report (vacuum)
open Letter.Period.Magnetic.Initial
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Symmetry (Compatible)
open Calibration.Symmetry
variable (ρ : Group3 →* Equiv.Perm A) (x : Table.Map F.Tone)
    {γ : ℝ} (s : Slot.Room F u θ γ)
local notation "P" => Orbit.project (F := F) (u := u) ρ

include hi hk in
theorem live_action (ht : S.η = θ)
    (hπ : Cube.Preserves F (Flow.value F.cost F.period_pos o θ.width))
    (hK : Compatible ρ K) (hclear : 1 < S.clearance)
    (hf : Calibration.Gap.Release.Colors s o S x Y)
    (hn : Full.Step.normalized ρ θ Y) (i : A) :
    Same θ o hA hu (S.action P x Y i) (Full.update S K Y i) := by
  subst θ
  intro W hW
  exact Cube.action_step S hi hπ hk hK hclear hn hf i W
    ⟨hW.valid,fun j => Or.inl (hW.outside j)⟩

include hi hR hμ hc hk in
theorem physical_iterates (ht : S.η = θ)
    (hπ : Cube.Preserves F (Flow.value F.cost F.period_pos o θ.width))
    (hK : Compatible ρ K) (hclear : 1 < S.clearance)
    (hf : ∀ Y, Full.Step.normalized ρ θ Y → Calibration.Gap.Release.Colors s o S x Y)
    (hn : Full.Step.normalized ρ θ Y) (hy : Measures θ hA hu R d μ Y U Z)
    (hZ : Moments μ Z) (l : ℕ) :
    Measures θ hA hu R d μ ((S.action P x)^[l] Y) ((step d K)^[l] U) Z := by
  have hN (k : ℕ) : Full.Step.normalized ρ θ ((S.action P x)^[k] Y) := by
    cases k with
    | zero => exact hn
    | succ k =>
      rw [Function.iterate_succ_apply',← ht]
      exact Full.Step.normalized_action S ρ x _
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    intro n L w hw a
    have he := live_action S θ hA hu o hi hk ρ x s ht hπ hK hclear
      (hf _ (hN l)) (hN l)
    exact (hR _ _ (product L θ o hA hu hv hi (fun i => he (a i)))).trans
      (transfer_at S hμ θ hA hu R o hv hi hR hc hk ht ih hZ _ L w hw a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
