module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Increment

/-! Combine all positive and zero response orders for one adjacent pair of reported alphabets. -/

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

theorem Image.prediction_finset {I : Type} {p : Law (Word X N)}
    (h : Image p (table q hq (box N)) (terminal y)) (S : Finset I) (F : I → Word X N → ℝ) :
    predictor p y hq (∑ i ∈ S, F i) = ∑ i ∈ S, predictor p y hq (F i) := by
  rw [← h.prediction_sum S F]
  exact congrArg (predictor p y hq) (funext fun _ => Finset.sum_apply ..)

theorem Image.prediction_diff {p : Law (Word X N)}
    (h : Image p (table q hq (box N)) (terminal y)) (F G : Word X N → ℝ) :
    predictor p y hq (F-G) = predictor p y hq F - predictor p y hq G :=
  h.prediction_sub F G

theorem scheduled_jet (p : Law (Word X N)) (α : X → M) (γ : X → C)
    (μ : Schedule) (v : Site) (t : ℕ) (E W : Word X N → ℝ) :
    μ.sweep (box N) v (fun S => prefixJet p (chart (branch α γ S)) t E W) =
      ∑ i ∈ range (t+1), ((i:ℝ)+1)⁻¹ • scheduled p α γ μ v i E W := by
  let F (i : ℕ) (S : Finset Site) := Fibre.response p (chart (branch α γ S)) i E W
  have he : (fun S => prefixJet p (chart (branch α γ S)) t E W) =
      ∑ i ∈ range (t+1), ((i:ℝ)+1)⁻¹ • F i := by
    funext S
    simp only [prefixJet,Finset.sum_apply,Pi.smul_apply,F]
  rw [he,map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

theorem Tilt.scheduled_jet [Nonempty X] (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (t+1) s l a w N) (hh : Homogeneous q)
    (hb : ActiveBand P (p N) α γ k (t+1) s) (hx : (Fintype.card X:ℝ) ≤ P.H)
    (hu : JetBudget P (t+1)) (μ : Schedule) :
    Turn P hh hq k N (24*(t+1)+11)
      (predictor (p N) y hq (μ.sweep (box N) 0
        (fun S => prefixJet (p N) (chart (branch α γ S)) t E E)) -
       (predictor (p N) y hq (prefixJet (p N) (terminal γ) t E (placed f N 0)) -
        predictor (p N) y hq (prefixJet (p N) (terminal α) t E (placed f N 0)))) := by
  have hs : ((range (t+1)).card:ℝ) ≤ P.H := by rw [card_range]; exact h.layout.count le_rfl
  have hp := h.send N
  rw [Balance.scheduled_jet,prefixJet,prefixJet]
  simp only [hp.prediction_finset,hp.prediction_smul,← sum_sub_distrib,← smul_sub]
  refine Turn.sum _ h.layout.order hs fun i hi => ?_
  have hj := mem_range.mp hi
  have ht : ActiveBand P (p N) α γ k i s :=
    fun S => BarrierBand.weaker (hb S)
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) hj.le)) le_rfl
  have hi' := he.scheduled_increment (h.lower hj.le (hu.degree _ hj.le)) hh ht hx μ
  rw [hp.prediction_sub] at hi'
  exact (hi'.smul (prefix_weight i)).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
