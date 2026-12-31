module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Stage

/-! At the first observation the marked test is known. At the last observation the constant response cancels after prediction. -/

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
open Meet.Taylor (table)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}

open StatisticalMechanics (mem_move)
variable {M C : Type} {α : X → M} {γ : X → C} {μ : Schedule}
open Meet.Taylor (logChange)
open Recovery.Letter (Sensor)
variable [Nonempty X] {Q : Law (Word X N)} {δ : ℝ} {L : ℕ} {D : Sensor X 0 L}
    {R : Finset Site → Word X N → ℝ}

omit [Nonempty X] in
theorem prefixJet_known {I : Type} {u : X → I} {W : X → ℝ} (h : Sees u W)
    (p : Law X) (t : ℕ) (E : X → ℝ) : prefixJet p u t E W = W := by
  rw [prefixJet_eq,show expect p u W = W from funext (expect_known p h)]
  refine add_eq_left.mpr ?_
  refine sum_eq_zero fun i hi => ?_
  cases i with
  | zero => exact False.elim (by have := (mem_Ico.mp hi).1; omega)
  | succ i => rw [response_known p h,smul_zero]

omit [Nonempty X] in
theorem Image.prefix_end {p : Law (Word X N)} (h : Image p (table q hq (box N)) (terminal y))
    (hW : Sees (terminal α) W) (t : ℕ) (E : Word X N → ℝ) :
    predictor p y hq (prefixJet p (terminal y) t E W) -
      predictor p y hq (prefixJet p (terminal α) t E W) =
      predictor p y hq (markedJet p (terminal y) t E W) := by
  have he : predictor p y hq (Balance.expect p (terminal y) W) = predictor p y hq W := by
    rw [predictor,predictor]
    refine congrArg _ (funext fun z => ?_)
    obtain ⟨x,rfl⟩ := h.surj z
    rw [← h.expect,← h.expect,expect_known _ (sees_expect _ _ _)]
  rw [prefixJet_known hW,prefixJet_eq,h.prediction_add,he,add_sub_cancel_left]

theorem Folio.endpoints (hF : Folio D δ Q (p N) α y n R) (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (t+1) s l a w N)
    (hh : Homogeneous q) (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (hb : StageBand P D δ (p N) k (t+1) s) (hx : (Fintype.card X:ℝ) ≤ P.H)
    (hc : JetClose P t j Q (p N)) (hl : ∀ x, |logChange Q (p N) x| ≤ P.H^12)
    (hd : Moment (p N) j (P.err 40) (logChange Q (p N)-E))
    (hf : Sees (terminal α) (placed f N 0)) (μ : Schedule) :
    Turn P hh hq k N (24*(t+1)+45+n) (predictor (p N) y hq (μ.sweep (box N) 0 R) -
      predictor (p N) y hq (markedJet (p N) (terminal y) t E (placed f N 0))) := by
  have ht := hF.turn he h hh hu hj hb hx hc hl hd μ
  rwa [(h.send N).prefix_end hf] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
