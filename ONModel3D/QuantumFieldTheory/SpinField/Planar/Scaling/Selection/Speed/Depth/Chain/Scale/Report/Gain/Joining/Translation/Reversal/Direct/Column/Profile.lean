module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.DirectionAt

/-! The chosen columns keep the original aperture and reproduce the exact clipped source with the actual price on each word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000



open Finset
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Acceleration.Bundle (Sheet)
open Shield.Zoom (Columns)
open Turn.Draw.Local (Panel)

variable (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    (R : Word A m → low Q Δ p)
    (Y : Panel X₀ z g o hp curve M P D)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}

open Shield.Frontier.Letter.Activation.Record (wordSlope)
open Reference (Letters)

variable (z g) in
def columns : Columns (Word A m) X₀.F (r*(1/2+δ)) r θ where
  pos := (Euclidean.source X₀ z g).pos
  lower := (Euclidean.source X₀ z g).lower
  small := (Euclidean.source X₀ z g).small
  protect := g.protect
  column := adjusted z.Y.probe z.source Q₀ R

variable [MeasurableSpace A] (base : Letters (Word A m))
    {W : Finset Site} (c : Inputs o) (mask₀ : ℕ → Bool) {i₀ : Site} {t : ℝ}

theorem price (ht : Y.Controlled t) (hi : i₀ ∈ W) (w : Word A m) :
    t * wordSlope (Y.trial base W c mask₀) t i₀ w =
      z.Y.probe w (Y.vector mask₀ t (c,some W) i₀) := by
  have he := congrArg Complex.re (Y.trial_real ht base hi c mask₀ w)
  rw [Complex.ofReal_re] at he
  rw [wordSlope,← he]
  by_cases hn : t = 0
  · rw [hn,Complex.ofReal_zero,(Y.trial base W c mask₀).zero]
    simp
  exact mul_div_cancel₀ _ hn

theorem reproduce (hR : Dual z.Y.probe R) (ht : Y.Controlled t) (hi : i₀ ∈ W) :
    ∑ w, (t * wordSlope (Y.trial base W c mask₀) t i₀ w) • (columns z g Q₀ R).column w =
      (Euclidean.source X₀ z g).column i₀ (Y.vector mask₀ t (c,some W)) := by
  simp only [price Y base c mask₀ ht hi]
  exact hR.recover z.source Q₀ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
