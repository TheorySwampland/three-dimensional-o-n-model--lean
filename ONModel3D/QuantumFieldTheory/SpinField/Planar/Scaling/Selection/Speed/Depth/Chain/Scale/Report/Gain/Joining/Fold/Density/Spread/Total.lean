module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Grid

/-! Identify the formal extensive insertion with the same translated cylinder used by the physical measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread

open Finset Reference
open WordJet (Direction)
open PowerSeries (coeff coeff_mk)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop block_place table_crop add_inside neg_inside)
open Actual.Update.Ring (combine_add moment_iff)
open Potential.Posterior (Envelope norm_sum)
open Potential.Cell (value block)
open Actual.Jet (Fields Laws point)
open scoped Classical

variable {A X : Type} {w r n m M N : ℕ}

open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord)
open Potential.Center (observe_eq)

theorem fits (N : ℕ) : 3*N/4 + N/16 ≤ N := by omega

theorem total_eq [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (V : Fields X q) (T : Laws A X S)
    (s : ℕ) (x : X) (i N : ℕ) :
    Backward.total (point hκ (hq s) (V s x) (T s x) i) N =
      packet (fits N) (value hκ hq V s x i (N/16)) := by
  funext y
  ext j
  rw [Backward.total,coeff_mk,packet,map_sum]
  change energy (Actual.Jet.layers hκ (hq s) (V s x) j i) N y = _
  rw [energy,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [value,coeff_mk,observe_eq,partialWord]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
