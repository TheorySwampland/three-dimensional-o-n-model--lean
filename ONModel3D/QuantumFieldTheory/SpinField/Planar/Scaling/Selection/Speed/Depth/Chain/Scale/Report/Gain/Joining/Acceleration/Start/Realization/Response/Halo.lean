module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Recover
import Mathlib.Tactic.Ring

/-! At each magnetic leg recover the halo of the stationary real table with its original magnetic unit. -/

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
variable [Nonempty κ] (ha : Ample F T F.bound) (hf : Fit F) (ht : Slot.Placement F (1/3))
local notation "H" => F.halo T S.density rfl S.motor.zeroth S.motor.zeroth_weight
local notation "U" => S.motor.soft.form
local notation "O" => (fun τ => Transfer.Shell.raw G T (R τ) (R τ) (V τ) (D τ) (L τ)
  (sampled (shell S) η x τ))

omit [Fintype κ] [DiscreteMeasurableSpace κ] [MeasurableSpace κ] [Nonempty κ] in
include e hp in
theorem proper {w : Flow.Family} (hw : Carrier G u r X w) : Proper F w := by
  have hr : G.ratio = F.ratio := by simp only [Frame.ratio,e.period,e.long]
  refine ⟨?_,?_⟩
  · rw [← hp,← hr]
    exact hw.1
  simpa only [Frame.Tuned,Frame.octave,e.period] using hw.2.1

include hp h hs ha hf ht in
theorem halo :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ {X : Finset Site} {p : Root}, Carrier G u r X p.2.2 →
      IsPoint p.2.2 p.2.1 →
      O τ p = (∑ i, v τ i * (H).form (R τ) (Transfer.Shell.root p,i)) * U (R τ) () := by
  filter_upwards [halo_series e S v ha hf ht,
    shell_point (r := r) e S v hp h hs ha hf ht,
    Transfer.RealArc.sampled_form e (shell S) rfl] with τ h₁ h₂ h₃ X p hw hm
  have hc := (proper e hp hw).point hf hm
  have hsum := (h₁ (Transfer.Shell.root p) hc).mul_right (U (R τ) ())
  rw [Transfer.Shell.raw]
  refine (hsum.congr_fun fun n => ?_).tsum_eq
  have hr : G.ratio = F.ratio := by simp only [Frame.ratio,e.period,e.long]
  dsimp only
  rw [hr,h₃,Transfer.RealArc.shell_form,
    integral_congr_ae (.of_forall (h₂ hw hm n))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
