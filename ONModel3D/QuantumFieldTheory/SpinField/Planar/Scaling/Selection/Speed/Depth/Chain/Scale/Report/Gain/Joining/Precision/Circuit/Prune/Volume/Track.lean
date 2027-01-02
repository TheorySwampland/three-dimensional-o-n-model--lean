module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! Track the actual projected initial reader and every successive magnetic
update with the original square-integrable exterior held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Finset Critical MeasureTheory Filter
open Reference (Reader)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Sensor (step)
open Letter.Packet.Field.Symmetry (Compatible Covariant)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Slot (Mass)
open Shield.Spectator.Placed (Observes Keeps)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u q v Δ d σ : ℝ}
    {n m : ℕ} (S : Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    {D : Set Item} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    (o : F.Tables) (hv : v < 1/2) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Keeps hA hv θ o D R) (hc : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)

structure Track (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (R : Mass F v →L[ℝ] ℝ)
    (D : Set Item) (d : ℝ) (μ : FieldLaw 2) (Z : Field 2 → ℝ)
    (Y : A → Mass F u) (U : ℕ → Reader A) (V : ℕ → A → Mass F u) : Prop where
  limit : Tendsto V atTop (𝓝 Y)
  read : ∀ j, Observes θ hA hu R D d μ (V j) (U j) Z

variable (ρ : Group3 →* Equiv.Perm A) (x : Table.Map F.Tone)
    {γ : ℝ} (s : Slot.Room F u θ γ) {a : Initial.Layout F u q} {Y' : A → Mass F u}

local notation "P" => Initial.Orbit.project (F := F) (u := u) ρ

include hi hR hμ hc hk in
theorem trajectory (ht : S.η = θ)
    (hπ : Calibration.Symmetry.Cube.Preserves F (Flow.value F.cost F.period_pos o θ.width))
    (hK : Compatible ρ K) (hclear : 1 < S.clearance)
    (hf : ∀ Y, Full.Step.normalized ρ θ Y → Calibration.Gap.Release.Colors s o S x Y)
    (ha : Initial.Admissible F θ d) (hr : Initial.Moving.Certified a θ d Y U)
    (hcov : Covariant ρ U) (ho : Spherical.SignedLaw μ)
    (hm : Initial.Moving.Bounded q μ) (hT : Tested R) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : products θ hA hu R D μ a ha Z)
    (hz : Tendsto (fun n => (S.action P x)^[n] (P Y)) atTop (𝓝 Y')) :
    Track θ hA hu R D d μ Z Y' (fun n => (step d K)^[n] U)
      (fun n => (S.action P x)^[n] (P Y)) := by
  have hn : Full.Step.normalized ρ θ (P Y) :=
    ⟨Calibration.Stationary.project_total _ hr.total,Initial.Orbit.idempotent _ _⟩
  have hy := projected_square_initial θ hA hu R ha hr hcov ho hm hT hZ hp
  exact ⟨hz,square_shifted_iterates S hμ θ hA hu R o hv hi hR hc hk ρ x s ht hπ
    hK hclear hf hn hy hZ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
