module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate each enlarged reference prediction at the unchanged physical layer and analytic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Locality (Packed)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Fintype I]
    {m j n N k : ℕ} {S : Finset Site} {D : Set Site}
    {K : Channel (width m) A} {Q : Model (↥S → A)}
    {B E W r : ℝ}
open Density.Outward (Place Forecast)
open Relay.Layout (domain)
open Relay.Trace.Dilate (layer exact_layer exact_test)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C s d : ℕ} {p : Site} {t t' : ℤ} {x : X}
    {hc : Meet.Mixing.Interior K} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {ε H M : ℝ}
local notation "S₀" => domain m (C*n)
local notation "Z₀" => TreeJet.Layout.outer m (2*C*n) (d/16)

def Leg (hc : Meet.Mixing.Interior K) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s t) (x : X) (k : ℕ) (r B E W : ℝ) (a : Place m C n d p) : Prop :=
  ∀ i : Fin 2, ∃ f,
    Prediction (table hb S₀ x) k r ↑(Z₀ p) (Entry.sample K _ (a.single hc).within)
      (fun z => Exchange.Lift.read mark (Relay.Positive.divisor mark U s t x d) i
        (z ⟨p,a.point⟩)) f B E ∧ ∀ o, testNorm k r (f o) ≤ W

theorem Leg.change {a : Place m C n d p} {hb : Baseline U s t}
    (h : Leg hc mark hb x k r B E W a) (e : t = t') (hb' : Baseline U s t') :
    Leg hc mark hb' x k r B E W a := by
  subst t'
  exact h

set_option maxHeartbeats 1800000 in
theorem leg (hb : Baseline U s (-(j:ℤ)))
    (hb' : Baseline (U ∘ layer 2) s (-((2*j:ℕ):ℤ))) (a : Place m C (2*j) d p)
    (h : Forecast hc mark hb' x k (ε/2) H (M/2) a) :
    Leg hc mark hb x k (Arm.test ε k j) (exp (2*H*j)) (exp (-M*j)) (exp (3*ε*j)) a := by
  let h₀ : Baseline U s (layer 2 (-((2*j:ℕ):ℤ))) := hb'
  have hp : Leg hc mark h₀ x k (Arm.test (ε/2) k (2*j)) (exp (H*((2*j:ℕ):ℝ)))
      (exp (-(M/2)*((2*j:ℕ):ℝ))) (exp (3*(ε/2)*((2*j:ℕ):ℝ))) a := h
  have he : Arm.test (ε/2) k (2*j) = Arm.test ε k j := by
    simpa only [Nat.cast_ofNat] using exact_test (by decide : 1 ≤ 2) ε k j
  have hv := hp.change (exact_layer (by decide) j) hb
  rw [he,Nat.cast_mul,Nat.cast_ofNat,show H*(2*j) = 2*H*j by ring,
    show -(M/2)*(2*j) = -M*j by ring,show 3*(ε/2)*(2*j) = 3*ε*j by ring] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
