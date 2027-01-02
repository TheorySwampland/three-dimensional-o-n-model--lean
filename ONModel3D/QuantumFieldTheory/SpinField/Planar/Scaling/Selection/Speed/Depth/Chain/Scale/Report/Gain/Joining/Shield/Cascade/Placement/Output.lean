module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Layout

/-! Condition on the real field before propagating a stopped letter. Every daughter used at the preceding level is in the same live set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}
open Frontier.Letter.Physical
open TreeLaw (fixedRows signals first live)
open Experiment.Reading (regroup)
open Thermal.Bond.Single (field)
open Recovery.Strong.Magnetic (info_mono)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset

attribute [local instance 2000] indexDecidable stopDecidable

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {pos : I → Point 2} {R : I → Spacing}
    {h u₀ : I → ℕ} {z₀ : I → Site}
open Frontier.Letter
open Experiment.Reading (groupedReader)

variable [Nonempty B]
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {n i : ℕ}

theorem start (P : Reference.Sensor Φ B) (H : Word B m → Law B) (ω : Φ)
    (hz : z ∈ L.leaf) :
    (fixedRows P L H ω).output H (Physical.Cut.neutral L) 0 z =
      ((regroup P m).read ω z).bind H := by
  rw [Experiment.Rows.output,Experiment.Rows.start,dite_eq_left hz]
  rfl

theorem recenter (hi : Stationary.Interior A n)
    (hd : ∀ k z, L.down k z = child m z)
    (hw : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (x : Point 2) (s : Spacing) (Δ : ℝ)
    (hz : (i,z) ∈ L.nodes) (hl : (⟨(i,z),hz⟩ : ↥L.nodes) ∈ live A)
    (H : Word B m → Law B) (b : B) :
    Measurable[info (cell (mesh s m i) x z)] fun ω =>
      ((fixedRows P L H (field Δ s (Letter.Packet.Field.Annulus.move (-x) ω))).output H
        (Physical.Cut.neutral L) i z).mass b := by
  induction i generalizing z b with
  | zero =>
    have hz₀ := (L.base _).mp hz
    have hv : z ∈ box n := hi ⟨z,hz₀⟩ hl
    rw [show mesh s m 0 = s.val by simp [mesh]]
    simp only [start P H _ hz₀,he z hv,Law.bind_mass,Law.mean]
    exact measurable_fun_sum _ fun w _ => (signal hw Δ s x z w).mul_const _
  | succ k ih =>
    let _ : MeasurableSpace Φ := info (cell (mesh s m (k+1)) x z)
    simp only [Experiment.Rows.output,Law.bind_mass,Law.mean,Law.array]
    refine measurable_fun_sum _ fun y _ => Measurable.mul_const ?_ ((H y).mass b)
    refine measurable_fun_prod _ fun d _ => ?_
    have hv := L.closed k z hz d
    have hp := TreeLaw.child_live (d := d) (j := ⟨(k,L.down k z d),hv⟩) hl rfl
    refine (ih hv hp (y d)).mono (info_mono ?_) le_rfl
    rw [hd]
    exact cell_level s.property x z k d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
