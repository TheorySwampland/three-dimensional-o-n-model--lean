module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rectangle

/-! On the full central rectangle the exterior product is one. The same unmodified vacuum observation therefore tests every letter and every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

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
    (ha : Advances S θ S.protect S.region.small o K (Orbit.project ρ))
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) X)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hr : Represents g θ Δ Y (rebase Q c U)) (hcov : Covariant ρ (rebase Q c U))
    (hT : ∃ W, T = rebase Q c W ∧
      Approaches (Q.map fun ω => c.val • ω) (fun j => (step Δ K)^[j] U) W)

include ht s hc hk hi ha hX hw hr hcov hT
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Translation.Placement (install)
open Experiment.Reading (groupedReader)
open Chart.Child (Pass word)
variable [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    {ℓ n M : ℕ} {Z : Translation.Tilt (Word A m)} {r : Spherical.Atlas.Resolution}
    {a : Spacing} {I : Site → Fin (r.count n)}
    {b : Translation.Placement.Outer (normalizedLaw Q) (groupedReader T Δ m) n M Z.zone}

open MeasureTheory
theorem direct_rows (hm : 0 < m)
    (hv : (Slot.scale F ℓ).val/2 < 1/2)
    (ho : Probe.Ordinary θ o (normalizedKernel Q) Δ)
    (hz : Z.zone ⊆ box M) (he : Z.base = (install b).draw (normalizedLaw Q))
    (τ : ℝ) {W : A → Mass F u} (hW : W = X S.op.base) :
    (∑ a, W a = vacuum F u θ) ∧
      (∀ w, Exterior F u w → ∀ a,
        test θ o S.protect S.region.small w (W a) =
        test θ o S.protect S.region.small w (Full.update S K W a)) ∧
      ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
        Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ,
      Probe.Direct θ S.protect o ℓ hv M O ∧ Pass ℓ θ S.protect hv o O ∧
      ∀ x : ↥(box M) → Word A m,
        O (fun i => word ℓ S.grading S.region.small S.protect θ W (x i)) =
          Chart.exposed Z τ (box M) x := by
  subst W
  obtain ⟨h₁,h₂⟩ := fixed_row ht hX ha
  obtain ⟨O,hD,hO,hx⟩ := Probe.direct (M := M) Δ θ S.protect S.region.small o ℓ hv S.grading
    s.normalized ho hi (observe ht s hc hk hi ha hX hw hr hcov hT) hm
  refine ⟨h₁,h₂,O,hD,hO,fun x => (hx x).trans ?_⟩
  rw [Chart.prior he]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only [Probe.table]
  rw [Chart.outside_value,Chart.external,sdiff_eq_empty_iff_subset.mpr hz,prod_empty,mul_one,
    Experiment.Domain.install_box hz b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
