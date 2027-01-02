module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Token

/-! Deposit the letter columns on their exact visited set. Erasing the private label gives the embedded sum of these tokens, including empty assignments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (marked marked_closed)
variable {κ Z : Type} {F : Frame κ} {u r B C K : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide}
set_option maxHeartbeats 500000
open Acceleration.Start (Token tag chart select deposit)
open Precision.Seed (embed mark measurable_mark project project_embed)
open Activation.Record (Scope Inside tokens unmarked_closed)
variable (D : Bare F u r X η θ B)
open Activation.Record (localAtoms wordCharge)
variable {A : Type} [Fintype A] (b₀ : Shield.Zoom.Columns A F u r θ) (I : Type) (z : Z)

def depositWord (Y : Finset Site) (w : ↥Y → A) : N (Token F u r X) :=
  if hy : Y ⊆ X then deposit F u r hy (b₀.placed Y w) else 0

def tokenAtoms (X : Finset Site) (v : Site → A → ℝ) (U : Finset Site) (l : ℕ) :=
  ∑ Y ∈ (U ∩ X).powersetCard l, ∑ w, wordCharge v Y w • depositWord (X := X) b₀ Y w

omit [Fintype A] in
theorem deposit_word (Y : Finset Site) (w : ↥Y → A) :
    N.reindex erase measurable_erase (b₀.source I z X Y w) =
      embed F u r X (depositWord b₀ Y w) := by
  by_cases h : Y ⊆ X
  · rw [Shield.Zoom.Columns.source,dite_eq_left h,depositWord,dite_eq_left h]
    apply N.ext
    intro f
    simp only [deposit,embed,N.eval_reindex]
    refine congrArg (N.eval _ _) (Table.ext fun p => ?_)
    simp only [N.pre_apply,erase,tracked,sites,Shield.Zoom.Columns.marked,inter_eq_left.mpr h]
    rfl
  rw [Shield.Zoom.Columns.source,dite_eq_right h,depositWord,dite_eq_right h,map_zero,map_zero]

theorem deposit_local (X : Finset Site) (v : Site → A → ℝ) (U : Finset Site) (l : ℕ) :
    N.reindex erase measurable_erase (localAtoms b₀ I z X v U l) =
      embed F u r X (tokenAtoms b₀ X v U l) := by
  simp only [localAtoms,tokenAtoms,map_sum,map_smul,deposit_word]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
