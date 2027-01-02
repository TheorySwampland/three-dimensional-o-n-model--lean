module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Locations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pack the exact product of marked readings with one true two-point normalization per template leg. -/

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
    {C s d l : ℕ} {p : I → Site} {t t' : ℤ} {x : X}
    {hc : Meet.Mixing.Interior K} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {ε H M : ℝ}
local notation "S₀" => domain m (C*n)
local notation "Z₀" => TreeJet.Layout.outer m (2*C*n) (d/16)
local notation "V₀" => TreeJet.Layout.inner m ((C*n)^N) l 0
open Relay.Layout (Placed)
open Survey (Index)

def word (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (t : ℤ) (x : X) (d : ℕ) (p : I → Site) (col : I → Fin 2)
    (h : ∀ i, p i ∈ S) : (↥S → A) → Direction :=
  ∏ i, fun z => Exchange.Lift.read mark (Relay.Positive.divisor mark U s t x d)
    (col i) (z ⟨p i,h i⟩)

set_option maxHeartbeats 2000000 in
theorem Locations.packed (a : Locations m C n d l p) (u : Placed m N (C*n) l 0)
    (hN : 3 ≤ N) (hn : Fintype.card I ≤ C*n) {hb : Baseline U s t} (col : I → Fin 2)
    (hB : 1 ≤ B) (he : 0 ≤ E) (hw : 0 ≤ W)
    (hf : ∀ i, Leg hc mark hb x k r B E W (a.positioned i)) :
    Packed K (table hb S₀ x) (C*n) N k r ↑V₀
      (word mark U s t x d p col (fun i => (a.positioned i).point)) (B^Fintype.card I)
      (E*Fintype.card I*B^Fintype.card I) (W^Fintype.card I) := by
  exact gather (fun i => Locality.record (a.positioned i) hc hN) a.apart
    (fun i => coe_subset.mpr (a.inside u i)) hn hB he hw (fun i => hf i (col i))

set_option maxHeartbeats 2000000 in
theorem Locations.price (a : Locations m C (2*j) d l p)
    (u : Placed m N (C*(2*j)) l 0) (hN : 3 ≤ N) {q : ℕ} (hn : q ≤ C*(2*j))
    (hq : Fintype.card I ≤ q) (hj : 1 ≤ j) {hb : Baseline U s (-(j:ℤ))} (col : I → Fin 2)
    (hH : 0 ≤ H) (he : 0 < ε)
    (hf : ∀ i, Leg hc mark hb x k (Arm.test ε k j)
      (exp (H*j)) (exp (-ask H q M*j)) (exp (3*ε*j)) (a.positioned i)) :
    Packed K (table hb (domain m (C*(2*j))) x) (C*(2*j)) N k (Arm.test ε k j)
      ↑(TreeJet.Layout.inner m ((C*(2*j))^N) l 0)
      (word mark U s (-(j:ℤ)) x d p col (fun i => (a.positioned i).point))
      (exp (Template.price H q*j)) (exp (-M*j)) (exp (Template.price (3*ε) q*j)) := by
  exact package hH he hj hq (a.packed u hN (hq.trans hn) col (one_le_exp_iff.mpr
    (mul_nonneg hH (Nat.cast_nonneg _))) (exp_pos _).le (exp_pos _).le hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
