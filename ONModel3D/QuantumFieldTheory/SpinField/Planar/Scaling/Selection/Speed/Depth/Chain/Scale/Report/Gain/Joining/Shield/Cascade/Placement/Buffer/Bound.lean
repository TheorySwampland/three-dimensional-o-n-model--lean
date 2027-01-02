module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Centered

/-! Estimate the selected shell averages by the nested array theorem at their actual radii. The centers may agree whenever the buffered annuli are separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Reference (Reader)
open Recovery.Layer.Band.Tree (child)
open Frontier.Letter.Physical
open Experiment.Reading (regroup)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset
open Frontier.Letter
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Physical.Stationary (mean)
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Buffered bandRing)
open scoped Classical

attribute [local instance 2000] indexDecidable stopDecidable

local notation "Φ" => Field 2

variable {B : Type} [Fintype B] [Nonempty B] {m n : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {Δ : ℝ}
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {Q : FieldLaw 2}
    {d : I → ℕ} {p : I → Spot}
    {δ : Position d → Spacing} {k u₁ : Position d → ℕ} {v : Position d → Site}
variable {t D : ℝ}
open Real (exp)

set_option maxHeartbeats 600000 in
theorem Layout.buffer_bound
    (a : Layout A s (fun z : Position d => (p z.1).x) δ k u₁ v)
    (hq : Radial.System Q Δ) (h₀ : Precision.Circuit.Prune.Nest.Admitted (normalizedLaw Q) t D)
    (ht : 100 ≤ t) (hw : Buffered p d t)
    (hR : ∀ z, (δ z).val = 10*Depth.Radial.Magnetic.Word.Restore.Product.reach p d t z)
    (hi : Stationary.Interior A n) (hd : ∀ k z, L.down k z = child m z)
    (hW : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (S : Finset (Position d))
    (f : ∀ i, (↥(shell (u₁ i) (v i)) → B) → ℝ)
    (hf : ∀ i, Measurable (a.sample P H i (f i)))
    (hr : ∀ i ∈ S, ∀ y, f i y ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i ∈ S, mean P (normalizedLaw Q) H (a.only i)
      (fun y => f i (fun w => y (a.entry i w))) ≤ exp (-t)) :
    mean P (normalizedLaw Q) H A (fun y => ∏ i ∈ S, f i (fun w => y (a.slot ⟨i,w⟩))) ≤
      t ^ (-(D*(S.card:ℝ))) := by
  rw [a.chosen hq S f hf]
  refine h₀.centered (ι := Position d) (a := bandRing p d ht) (S := S)
    (X := fun i => a.centered P H Δ i (f i)) hq (hw.restrict ht S)
    ?_ (fun i h => a.centered_range P H Δ i (hr i h))
    (fun i h => (a.single hq i (f i) (hf i)).trans_le (hm i h))
  intro i _
  have hloc := a.centered_local hi hd hW he H Δ i (f i)
  have hδ : δ i = (⟨(bandRing p d ht i).size,(bandRing p d ht i).live⟩ : Spacing) :=
    Subtype.ext (hR i)
  rw [hδ] at hloc
  exact hloc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
