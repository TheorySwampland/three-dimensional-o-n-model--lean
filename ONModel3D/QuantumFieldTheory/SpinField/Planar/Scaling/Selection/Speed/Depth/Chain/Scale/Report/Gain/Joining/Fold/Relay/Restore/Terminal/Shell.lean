module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Signed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the per-leg discrepancies against a bounded interior observable. The estimate holds for either terminal table and is independent of both choices of positive-degree data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1800000

open Critical MeasureTheory NonGaussian Reference Filter Finset
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open TreeJet (Kernel Model)
open TreeJet.Entry (sample)
open TreeJet.Layout (sensor)
open Layout (Readout level wall mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {A κ : Type} [Fintype A] [Fintype κ]
    {ε D β η C δ H c : ℝ} {m N j B n i L l : ℕ} {p x : Site} {R ρ r : Spacing}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {g g₁ g₀ : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n} {hp : ‖p‖ ≤ width m}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "d" => Layout.smallWall L ρ (Flow.Mark.Book.unit b) v

open WordJet
open Meet.Marker (word)
open TreeJet.Replace (Factors localize word_bounded)
open Relay.Relative (CutPrice ClearAt)

theorem Close.shell (hr : Close h hi P Q g₁ g C η) (hd : Resolved hν h hi P g D δ)
    (hL : (B:ℝ)^n ≤ R.val*width L)
    (hb : ∀ s, (b.scheme s).Bounded l H) (he : 0 ≤ η) (ht : CutPrice c) (hc : 0 < c)
    (f f' : Readout A Direction m N j ρ)
    (z : κ) (X : Observable) (hx : IsBoundedObservable X) (hs : DependsOn X (box M : Set Site)) :
    |∫ σ, ((h.outside hi f g z).reading P α -
      (h.outside hi f' g₁ z).reading P α) σ * X σ ∂ν.toMeasure| ≤
        TreeJet.Replace.loss l H (c*c) (max 1 (c*max C D)) * η * prediction X M := by
  obtain ⟨hl,hv⟩ := Layout.length_rear hb z
  have ha (F' : Readout A Direction m N j ρ) (G' : Readout A ℝ m N j ρ) :
      (h.outside hi F' G' z).reading P α =
      ∑ w : (b.outer z).support, (b.outer z w.val * (w.val.val.scale b.base)⁻¹) •
        observation (h.rear hi z w) P G' := rfl
  rw [ha,ha]
  have hm := le_max_left 1 (c*max C D)
  have hp := prediction_nonneg X M
  refine le_trans (TreeJet.Replace.signed_outer
    (fun w => (h.rear hi z w).read.shifted_bounded P α _)
    (fun w => (h.rear hi z w).read.shifted_bounded P α _) hv
    (show 0 ≤ (l:ℝ)*(c*(c*η*(max 1 (c*max C D))^l))*prediction X M by positivity) hx ?_)
      (le_of_eq ?_)
  · intro w
    rw [observation_eq _ P T,observation_eq _ P T]
    exact price_word (hr.compare hd hL z w) hν he hc ht (hd.outside z w) hx hs
      ((Fintype.card_fin _).trans_le (hl w))
  unfold TreeJet.Replace.loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
