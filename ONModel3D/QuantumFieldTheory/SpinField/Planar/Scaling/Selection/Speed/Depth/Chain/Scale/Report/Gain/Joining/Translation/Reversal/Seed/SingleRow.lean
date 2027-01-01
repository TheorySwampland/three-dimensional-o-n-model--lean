module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.LocalAtoms

/-! Split the reverse graph into the responses to one assigned word at a time. The assignment is inserted only at its actual degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}

omit [MeasurableSpace A] [Nonempty A]

def singleRow (X Y : Finset Site) (w : ↥Y → A) (l : ℕ) : N (State I Z F u r X) :=
  if Y.card = l then b₀.source I z X Y w else 0

theorem split_row (X : Finset Site) (v : Site → A → ℝ) (U : Finset Site) :
    localAtoms b₀ I z X v U =
      ∑ Y ∈ (U ∩ X).powerset, ∑ w, wordCharge v Y w • singleRow b₀ I z X Y w := by
  funext l
  rw [localAtoms,powersetCard_eq_filter,sum_filter]
  simp only [Finset.sum_apply,Pi.smul_apply,singleRow]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : Y.card = l
  · simp only [h,ite_true]
  simp only [h,ite_false,smul_zero,sum_const_zero]

theorem split_active {W : Finset Site} (D : Record F (State I Z F u r X) η θ C W)
    (v : Site → A → ℝ) (U : Finset Site) (n : ℕ) :
    D.activation (localAtoms b₀ I z X v U) tracked measurable_tracked X n =
      ∑ Y ∈ (U ∩ X).powerset, ∑ w, wordCharge v Y w •
        D.activation (singleRow b₀ I z X Y w) tracked measurable_tracked X n := by
  rw [split_row]
  change D.activateLinear tracked measurable_tracked X n _ = _
  simp only [map_sum,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
