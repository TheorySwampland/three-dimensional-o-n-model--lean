module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Transfer

/-! Throughout the finite magnetic iteration only the normalized free rows are updated. The exterior density and its designated region remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Finset Critical MeasureTheory
open Reference (Reader Channel)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Moments product_tested Polynomial)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Sensor (step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Slot (Mass)
open Shield.Spectator
open Shield.Spectator.Placed (Avoid Observes Keeps)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u q v Δ d σ : ℝ}
    {n m : ℕ} (L : Layout F u v n) (S : Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    {D : Set Item} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ d (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Keeps hA hv θ o D R) (hc : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)

set_option maxHeartbeats 1400000

open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Symmetry (Compatible)
open Calibration.Symmetry
variable (ρ : Group3 →* Equiv.Perm A) (x : Table.Map F.Tone)
    {γ : ℝ} (s : Slot.Room F u θ γ)
local notation "P" => Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ

include hi hR hμ hc hk in
theorem square_shifted_iterates (ht : S.η = θ)
    (hπ : Cube.Preserves F (Flow.value F.cost F.period_pos o θ.width))
    (hK : Compatible ρ K) (hclear : 1 < S.clearance)
    (hf : ∀ Y, Full.Step.normalized ρ θ Y → Calibration.Gap.Release.Colors s o S x Y)
    (hn : Full.Step.normalized ρ θ Y) (hy : Observes θ hA hu R D d μ Y U Z)
    (hZ : MemLp Z 2 μ.toMeasure) (l : ℕ) :
    Observes θ hA hu R D d μ ((S.action P x)^[l] Y) ((step d K)^[l] U) Z := by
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
    intro n L hl w hw a
    have he := Visit.live_action S θ hA hu o hi hk ρ x s ht hπ hK hclear
      (hf _ (hN l)) (hN l)
    refine Eq.trans (hR.replace hi hl (fun i => he (a i))) ?_
    exact square_shifted_transfer S hμ θ hA hu R o hv hi hR hc hk ht ih hZ _ L hl w hw a

include hi hR hμ hc hk in
theorem shifted_iterates (ht : S.η = θ)
    (hπ : Cube.Preserves F (Flow.value F.cost F.period_pos o θ.width))
    (hK : Compatible ρ K) (hclear : 1 < S.clearance)
    (hf : ∀ Y, Full.Step.normalized ρ θ Y → Calibration.Gap.Release.Colors s o S x Y)
    (hn : Full.Step.normalized ρ θ Y) (hy : Observes θ hA hu R D d μ Y U Z)
    (hZ : Moments μ Z) (l : ℕ) :
    Observes θ hA hu R D d μ ((S.action P x)^[l] Y) ((step d K)^[l] U) Z :=
  square_shifted_iterates S hμ θ hA hu R o hv hi hR hc hk ρ x s ht hπ hK hclear hf hn hy hZ.square l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
