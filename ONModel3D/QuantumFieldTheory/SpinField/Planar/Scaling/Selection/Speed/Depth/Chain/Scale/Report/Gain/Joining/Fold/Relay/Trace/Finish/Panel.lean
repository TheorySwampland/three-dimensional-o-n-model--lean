module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Use the exact requested ring and the free reference at its own physical radius for the last report. -/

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

abbrev panel (h : Placed m N j d p) (hc : Meet.Mixing.Interior K)
    (P : Sensor A 0 L) : Panel (↥(domain m j) → A) :=
  Lag.Endcap.Gap.panel hc P h

set_option maxHeartbeats 1200000 in
theorem reading (h : Placed m N j d p) (hσ : 0 < σ)
    (ha : Output Q (panel h hc P) k (Arm.test σ k j) ((d:ℝ)^3) X c e z)
    (hb : exp (σ*j)*c ≤ H) (he : exp (σ*j)*e ≤ η) (hm : exp (σ*j)*z ≤ α) :
    Reading hc Q P N k d p H η α X := by
  obtain ⟨f,hf,hf'⟩ := (ha.unit (by positivity) hσ).mono hb he hm
  have hd : 0 < d := by have := h.room.minimum; omega
  refine ⟨h,f,hf,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (d:ℝ)^3),mul_comm]
  exact hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
