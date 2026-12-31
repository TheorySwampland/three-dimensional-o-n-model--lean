module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Assemble

/-! Sum the charged posterior coefficients and pay the likelihood remainder once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
open Meet.Taylor (table logChange)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}
variable {Q : Law (Word X N)}

set_option maxHeartbeats 500000 in
theorem Tilt.drift (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (t+1) s l a w N) (hh : Homogeneous q) (hu : JetBudget P (t+1))
    (hj : Fibre.order (t+1) k ≤ j) (hb : Bulk P (p N) j a w 8 12 G g)
    (hG : Sees (terminal y) G)
    (hF : ∀ x, |logChange Q (p N) x| ≤ P.H^12)
    (hd : Moment (p N) j (P.err 40) (logChange Q (p N)-E))
    (hw : Moment (p N) j (P.err 40) (W-placed g N 0))
    (hc : JetClose P t j Q (p N)) (hW : ∀ x, |W x| ≤ P.H^8) :
    Turn P hh hq k N (24*(t+2)+49) (predictor (p N) y hq
      (fun x => expect Q (terminal y) W x - expect (p N) (terminal y) W x)) := by
  have hk := h.layout.order
  let F := fun i => Fibre.response (p N) (terminal y) (i+1) (logChange Q (p N)) W
  have h₁ : ∀ i ∈ range (t+1), Turn P hh hq k N (24*(t+2)+47)
      (predictor (p N) y hq (F i)) := by
    intro i hi
    have hi' : i+1 ≤ t+1 := mem_range.mp hi
    exact (he.cancel_actual (h.lower hi' (hu.degree _ hi')) hh ((order_mono _ hi').trans hj)
      hb hG hF hd hw).relax (by omega)
  have hs : ((range (t+1)).card:ℝ) ≤ P.H := by rw [card_range]; exact h.layout.count le_rfl
  have ht := Turn.sum _ hk hs h₁
  rw [← (h.send N).prediction_sum] at ht
  have hl := hc.posterior (terminal y) hW (P.pow_pos 8)
  rw [P.err_mul] at hl
  have hr : Moment (p N) k (P.err 10) (fun x =>
      (expect Q (terminal y) W x - expect (p N) (terminal y) W x) -
        ∑ i ∈ range (t+1), F i x) := by
    refine (hl.reduce_order hk ((order_self _ _).trans hj)).dom fun x => le_of_eq ?_
    simp only [posteriorJet,sum_range_succ' _ (t+1),Fibre.response_zero,F]
    rw [sub_sub,add_comm (expect _ _ _ x)]
  have h₂ := ((h.send N).turn_direct (hh := hh) hk hr).add ht hk
  rw [sub_add_cancel] at h₂
  exact h₂.relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
