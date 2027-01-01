module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Draw

/-! The iterated fixed-reader identity compares the exact annular experiment with arbitrarily fine field observations, without changing the sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Joining.Passage.Prediction (apply apply_bound mean_bound Accurate Probe sample replace)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Trace (Buffered Fixed pack Packed cells_pack)
open Joining.Passage.Prediction (route charge)
open Carrier.Tier (Route)
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (push extent child)
open MeasureTheory
open Meet.Mixing.Private (observe array)
open Meet.Erase (inputs rows)

variable {A Y : Type} [Fintype A] {m n H : ℕ} {V I O W T : Finset Site} {E D c κ : ℝ}
    {K : Channel (width m) A}

open Letter.Packet.Field (Realizes push_fixed)
open Joining.Noise (fine)
open Stress (ConformalLaw)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {Δ a : ℝ} {q : Letters A} {U : Reader A}

theorem fixed_tree (hc : Meet.Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hu : Realizes μ Δ K q U a) (hw : W ⊆ V) (t n : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ f : LettersOn A W → ℝ,
      observe (fine Δ (extent m n) U) (canvas m V (t+1+(n+1)))
        (tree hc hw (t+1+(n+1)) f) ω =
        (branch hc W t (U.sensor.read ω)).mean f := by
  filter_upwards [push_fixed hc hμ hu n] with ω hω
  intro f
  rw [observe,array,tree_average,branch,Function.iterate_add_apply,hω]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
