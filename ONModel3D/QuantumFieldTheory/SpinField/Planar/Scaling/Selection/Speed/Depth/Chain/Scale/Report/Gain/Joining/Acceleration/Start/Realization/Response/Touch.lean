module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Contact

/-! Recover each physical contact simultaneously at every admissible point in the same neighborhood of the stationary arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {W : Values} (S : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (hp : G.protect = F.protect)
    {K u r b : ℝ} {X : Finset Site}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
local notation "V" => column e S v
local notation "D" => matrix e S
local notation "L" => sampled (shrink S) η x
open Transfer.Shell (Root)
open Transfer.RealArc (shell)
open Start.Contact (Key exterior)
variable [Nonempty κ] (ha : Ample F T F.bound) (hf : Fit F) (ht : Slot.Placement F (1/3))
local notation "O" => (fun τ => Transfer.Shell.raw G T (R τ) (R τ) (V τ) (D τ) (L τ)
  (sampled (shell S) η x τ))
local notation "tip₀" => (fun τ p (k : Key G d) => Seam.Tip.response T (Prod.fst k) (Prod.snd k)
  (Start.Contact.drive S.motor e v k τ) (R τ) p)

include hp h hs ha hf ht

theorem touch :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ {X : Finset Site} {p : Root}, Carrier G u r X p.2.2 →
      IsPoint p.2.2 p.2.1 →
      O τ p + ∑ k : Key G d, tip₀ τ p k =
        ∑ i, v τ i * S.motor.touch.form (R τ) (Transfer.Shell.root p,i) := by
  filter_upwards [halo (r := r) e S v hp h hs ha hf ht,counterterm e S.motor v ha hf]
    with τ h₁ h₂ X p hw hm
  rw [h₁ hw hm,h₂,contact_form S.motor ha]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
