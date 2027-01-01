module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Local

/-! Use the clipped generator for the active sites only. Its bound is independent of how many letters were left unselected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Translation (Tilt Test)
open Translation.Vacuum (average)
open Translation.Attach (marked sheet)
open Reference (entries)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (Z : Tilt A) (P : ∀ Y : Finset Site, (↥Y → A) → N W)
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) {t : ℝ}

open Real (exp)
variable {U : Finset Site} {C : ℝ} {w : W}

open Route.Trace (restrict_atoms site_grade atoms_zero atoms_empty)
variable {Z P D₀ sites} {δ K : ℝ}
    (d : D₀.Crops sites w) (h : Presented Z P D₀ sites U C w)
    (hs₀ : Measurable sites)
    (hd : D₀.closed)
    (ho : ∀ n, (D₀.operation n).Local (grade (fun x => (sites x).card)))
    (ht : Z.Disk δ K) (hz : |t| < δ) (hc : 0 ≤ C)

include d h hd ht hz hc in
theorem selected_price {Y : Finset Site} (hy : Y ⊆ Z.zone) (hn : Y.card ≤ n)
    (hY : Y.Nonempty) :
    ‖D₀.activation (atoms Z 1 U (spread Z P) t) sites hs₀ Y n‖ ≤
      (D₀.majorant (exp θ.val*seedCost C K)^2)^n := by
  have hp : 1 ≤ exp θ.val*seedCost C K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr θ.nonneg) (seedCost_one _ _)
  exact (d.scope Y hy).bound (restrict_atoms (f := 1) (t := t) h.on_set) hd (d.closed Y hy)
    hs₀ hs₀ hp (atoms_nonempty Z 1 _ ht hz hc h.bound hY) hn

include h ho in
theorem active_zero {Y : Finset Site} (hn : n < Y.card) :
    D₀.activation (atoms Z 1 U (spread Z P) t) sites hs₀ Y n = 0 :=
  D₀.activated_order _ sites hs₀ (ho n) (site_grade h.on_set) hn

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
