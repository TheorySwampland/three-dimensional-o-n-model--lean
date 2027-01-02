module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Signal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! For a polynomial radius the original truncated insertion can be read directly from the first cell. No arm is needed at those radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center width_pos)
open Recovery.Letter (Sensor Word)
open TreeJet (Kernel Model Transferable StableLaw Passage)
open Relay.Layout (Placed Plan domain wall height level)
open Real (exp)
open scoped Classical Topology

attribute [local instance] Panel.finite

variable {A : Type} [Fintype A] {m N j k L d B n i D n₀ : ℕ}
    {p : Site} {K : Channel (width m) A} {Q : Model (↥(domain m j) → A)}
    {hc : Meet.Mixing.Interior K} {P : Sensor A 0 L}
    {σ α M H δ η γ θ u v c e z : ℝ} {R ρ τ b r : Spacing}
    {X : (↥(domain m j) → A) → Direction}

local notation "W" => width L*d
local notation "U" => (TreeJet.Layout.outer m (j^N) d p : Set Site)
local notation "I" => (TreeJet.Layout.inner m (j^N) d p : Set Site)

open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable [Nonempty A]

set_option maxHeartbeats 1500000 in
theorem direct (h : Placed m N j d p) (hd : 8*j^2 ≤ d)
    (hD : TreeJet.Layout.budget m N ≤ D)
    (ht : Transferable K D j k (Arm.test σ k j) δ η Q)
    (hs : StableLaw K D j k (Arm.test σ k j) γ η Q)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1) (hσ : 0 < σ)
    (V : Word A (j^2) → Direction)
    (hz : StatisticalMechanics.move p (box (j^2)) ⊆ domain m j) :
    Output Q (panel h hc P) k (Arm.test σ k j) ((d:ℝ)^3)
      (Relay.center Q ((Truncate.cut k (exp (σ*j)) ∘ V) ∘ crop hz))
      (3*(6*exp (σ*j))) (η*(6*exp (σ*j))) ((d:ℝ)^3*(3*(6*exp (σ*j)))) := by
  let t := Arm.test σ k j
  let f := Truncate.restricted p (Truncate.cut k (exp (σ*j)) ∘ V)
  let Y : (↥(domain m j) → A) → (↥(Layout.initial p j) → A) := Meet.Reading.project hz
  let T := Truncate.signal Q Y f
  have hf : ∀ y, testNorm k t (f y) ≤ exp (σ*j) :=
    Truncate.bound_restricted (Real.exp_pos _).le (TreeJet.test_le hσ k j) (Real.exp_pos _).le V p
  have hh : Q.Faithful (Kernel.reveal Y) k t γ η := Truncate.sparse h hd hD hs
  have hb : ∀ y, testNorm k t (T y) ≤ 6*exp (σ*j) :=
    Truncate.bounded hh hγ hγ' he' f (Real.exp_pos _).le hf
  have hp := h.first_passage hd hc hD ht
  have hv (o) := Q.predict_bound (h.sample hc) (h.first hd A) hδ hδ' T hb o (hp.positive o)
  rw [Truncate.placed (z := p) (n := j^2) hz,Truncate.centered]
  exact ⟨_,⟨hp.paired hδ hδ' he T (by positivity) hb,hv⟩,mul_le_mul_of_nonneg_left
    (((panel h hc P).charge).mean_bound hv) (by positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
