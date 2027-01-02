module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Reverse

/-! The inverse graph paired with unvisited letters belongs to the actual recorded support. The equality also holds after summing the series and forgetting the site register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal

variable {κ Z : Type} {F : Frame κ} {T : Tuning κ}
    {V Y X : Finset Site} {S R : Finset ↥V} {i : ↥V}
    {B C K u r b t : ℝ} {η θ a : Wide} {s : ℝ≥0}
    {D : Bare F u r X η θ B} {D' : Bare F u r X η θ C}

set_option maxHeartbeats 900000

open Shield.Zoom (Columns)
open Activation.Record (row unmarkedGraph)
variable [Fintype Z] {A : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (c : Columns A F u r θ) (z : Z)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (T₀ : Translation.Tilt A)
    {Q : Kernels ↥V Z F u r T₀.zone η θ B C K}
    (hQ : Keeps Q)
    (d : Record.Crops (record Q) tracked (Label.start z,∅,Acceleration.Support.unit F u r T₀.zone))
    {U W : Finset Site}

def OnBoard (W : Finset Site) (w : Label.State ↥V Z F u r X) :=
  Carrier F u r W w.2.val ∧ Disjoint W (unassigned V w.1.seen) ∧
    ∀ i : ↥V, i.val ∈ W ↔ i ∈ w.1.seen

omit [Fintype Z] in
theorem Sound.on_board {w : State ↥V Z F u r X} (h : Sound w) (hw : tracked w = W) :
    OnBoard W (forget w) := by
  have hh := h.result hw
  rw [h.tracked_eq] at hw
  exact ⟨hh.1,hh.2,by rw [← hw]; exact h.2⟩

include hQ d in
theorem support (hu : U ⊆ T₀.zone) (hw : W ⊆ T₀.zone)
    (hd : Disjoint U V) (t : ℝ) (f : Table.Map (Label.State ↥V Z F u r T₀.zone))
    (hf : ∀ w, OnBoard W w → f w = 0) :
    N.eval _ (unmarkedGraph T₀ c z Q ha hb U t W) f = 0 := by
  rw [unmarkedGraph,N.eval_reindex]
  let R := fun j : ℕ => t^j • row T₀ c z Q ha hb U t W j
  let L := (N.eval _).flip (N.pre forget measurable_forget f)
  change L (∑' j, R j) = 0
  by_cases hs : Summable R
  · rw [L.map_tsum hs]
    suffices ∀ j, L (R j) = 0 by simp only [this,tsum_zero]
    intro j
    change N.eval _ (t^j • row T₀ c z Q ha hb U t W j) _ = 0
    rw [map_smul,_root_.smul_apply]
    refine smul_eq_zero_of_right _ (coefficient c z ha hb T₀ hQ d hu hw hd t j _ ?_)
    intro w he h
    rw [N.pre_apply]
    exact hf _ (h.on_board he)
  rw [tsum_eq_zero_of_not_summable hs,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
