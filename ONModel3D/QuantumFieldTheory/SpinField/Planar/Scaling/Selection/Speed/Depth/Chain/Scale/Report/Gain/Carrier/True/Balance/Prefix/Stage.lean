module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Route
import Mathlib.Tactic.Abel

/-! Telescope the integrated jet over all intermediate alphabets of the private history. -/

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

def StageBand (P : Precision) (D : Sensor X 0 L) (δ : ℝ) (p : Law (Word X N))
    (k d s : ℕ) : Prop :=
  ∀ {M C : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {U : Sensor M 0 L} {V : Sensor C 0 L} {α : X → M} {γ : X → C},
    Reads D U α → Reads D V γ → Tier.Masks U V δ → ActiveBand P p α γ k d s

omit [Nonempty X] in
theorem Image.prediction_add {p : Law (Word X N)}
    (h : Image p (table q hq (box N)) (terminal y)) (F G : Word X N → ℝ) :
    predictor p y hq (F+G) = predictor p y hq F + predictor p y hq G := by
  apply eq_add_of_sub_eq
  rw [← h.prediction_diff,add_sub_cancel_right]

omit [Nonempty X] in
theorem Image.prediction_zero {p : Law (Word X N)}
    (h : Image p (table q hq (box N)) (terminal y)) :
    predictor p y hq 0 = 0 := by
  have he := h.prediction_diff 0 0
  rwa [sub_self,sub_self] at he

theorem Tilt.stage (he : Tilt P a w E f) (h : FrameAt P p y hq k (t+1) s l a w N)
    (hh : Homogeneous q) (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (hb : ActiveBand P (p N) α γ k (t+1) s) (hx : (Fintype.card X:ℝ) ≤ P.H)
    (hc : JetClose P t j Q (p N)) (hl : ∀ x, |logChange Q (p N) x| ≤ P.H^12)
    (hd : Moment (p N) j (P.err 40) (logChange Q (p N)-E)) (μ : Schedule) :
    Turn P hh hq k N (24*(t+1)+45)
      (predictor (p N) y hq (μ.sweep (box N) 0
        (fun S => score Q (p N) (chart (branch α γ S)))) -
       (predictor (p N) y hq (prefixJet (p N) (terminal γ) t E (placed f N 0)) -
        predictor (p N) y hq (prefixJet (p N) (terminal α) t E (placed f N 0)))) := by
  have hk := h.layout.order
  have h₀ : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  have hm := μ.sweep_close h₀ hk (i := 12*(t+1)+43) (P := P)
    (f := fun S => score Q (p N) (chart (branch α γ S)))
    (g := fun S => prefixJet (p N) (chart (branch α γ S)) t E E)
    (fun _ => hc.prefix hk hu hj hl
      (fun x => (he.bound h.layout.room x).trans (P.pow_mono (by decide))) hd _)
  exact (((h.send N).turn_direct (hh := hh) hk hm).chain
    (he.scheduled_jet h hh hb hx hu μ) hk).relax (by omega)

omit [Nonempty X] in
theorem Turn.congr {V W : Hilbert q} (h : Turn P hh hq k N i V) (he : V = W) :
    Turn P hh hq k N i W := he ▸ h

theorem Folio.turn (hF : Folio D δ Q (p N) α γ n R) (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (t+1) s l a w N)
    (hh : Homogeneous q) (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (hb : StageBand P D δ (p N) k (t+1) s) (hx : (Fintype.card X:ℝ) ≤ P.H)
    (hc : JetClose P t j Q (p N)) (hl : ∀ x, |logChange Q (p N) x| ≤ P.H^12)
    (hd : Moment (p N) j (P.err 40) (logChange Q (p N)-E)) (μ : Schedule) :
    Turn P hh hq k N (24*(t+1)+45+n) (predictor (p N) y hq (μ.sweep (box N) 0 R) -
       (predictor (p N) y hq (prefixJet (p N) (terminal γ) t E (placed f N 0)) -
        predictor (p N) y hq (prefixJet (p N) (terminal α) t E (placed f N 0)))) := by
  induction hF with
  | nil =>
    rw [map_zero,(h.send N).prediction_zero,sub_self,sub_self]
    exact Turn.small ((NormLE.zero _ _).mono (P.err_nonneg _))
  | cons ha hc' hm _ hh' ih =>
    have hs := he.stage h hh hu hj (hb ha hc' hm) hx hc hl hd μ
    have ht := hs.add ih h.layout.order
    rw [funext fun S => funext (hh' S)]
    rw [show ∀ f g : Finset Site → Word X N → ℝ,
      μ.sweep (box N) 0 (fun S x => f S x + g S x) =
      μ.sweep (box N) 0 f + μ.sweep (box N) 0 g from fun _ _ => map_add _ _ _,
      (h.send N).prediction_add]
    exact (ht.relax (by omega)).congr (by abel)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
