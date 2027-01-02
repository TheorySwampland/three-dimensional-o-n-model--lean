module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price one transfer at a bounded ratio. The actual clipped prediction is used both for the exterior tests and for the inner free-box estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

open TreeJet (Model)
open Selection.Observation.Estimate
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site} {Q : Model (↥S → A)}
    {Y : ∀ d, Placed m N j d p → Ring A S} {N₁ γ : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}

def Available (w : Price ν m ε) (Q : Model (↥S → A))
    (Y : ∀ d, Placed m N j d p → Ring A S) (k L : ℕ) (γ η M N₁ : ℝ) :=
  ∀ {a d : ℕ} (u : Placed m N j a p) (v : Placed m N j d p), 16*a ≤ d →
    Segment Q k γ w.δ η (Y a u) (Y d v) (contraction w L a d)
      (M*N₁*Single.price ν w.exponent (width L*a) (height L d)) M

structure Priced (Q : Model (↥S → A)) (k : ℕ) (γ η : ℝ) (T : Ring A S)
    (X : Fin 2 → (↥S → A) → Direction) (f : Fin 2 → T.Out → Direction) (K B : ℝ)
    : Prop extends Forecast Q k γ η T X f K where
  mass : ∀ i, T.charge.mass k γ (f i) ≤ B

theorem advance (s : Available w Q Y k L γ η M N₁)
    (he : 0 ≤ η) (hM : 1 ≤ M) (hcost : 18*M ≤ exp (ε*w.q))
    (u : Placed m N j a p) (v : Placed m N j d p)
    (hv : Position m (j^N) d p)
    (hs : 16*a ≤ d) (hd : d ≤ 16*w.step*a)
    (hB : 0 ≤ B) (hb : 1 ≤ B*unit ν L a) (hK : η*K ≤ 1)
    {f : Fin 2 → (Y a u).Out → Direction}
    (hf : Trial Q k γ η (Y a u) X f K)
    (hm : ∀ i, (Y a u).charge.mass k γ (f i) ≤ B*unit ν L a) :
    Priced Q k γ η (Y d v) X (next Q k γ w.δ (Y a u) (Y d v) f) (3*K)
      (exp (2*ε*w.q)*B*unit ν L d) := by
  have h := s u v hs
  have ha : 0 < a := by have := u.room.minimum; omega
  have hχ := positive w L a d
  have hw := w.tolerance
  refine ⟨h.advance hw.le w.small he hf,fun i => ?_⟩
  have ht := hf.tested i
  refine (h.local_mass hχ hw.le w.small (Wedge.signed hf.colors le_rfl i)
    ht.link.left.nonneg ht.bound).trans ?_
  refine le_trans ?_ (payment w hv ha hs hd hM hcost hB hb hK)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hm i) (zero_le_one.trans hM)) le_rfl)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
