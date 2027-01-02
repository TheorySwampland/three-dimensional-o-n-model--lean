module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Guard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Small polynomial stopping radii can be paid in full by the spare part of the requested exponential rate. -/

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
    {A₀ L₀ W₀ : ℝ} {b₀ : ℕ}

theorem local_read (h : Placed m N j d p) (hd : 8*j^2 ≤ d)
    (hD : TreeJet.Layout.budget m N ≤ D)
    (ht : Transferable K D j k (Arm.test σ k j) δ η Q)
    (hs : StableLaw K D j k (Arm.test σ k j) γ η Q)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1) (hσ : 0 < σ)
    (ha : Guard j b₀ σ α H M η A₀ L₀ W₀)
    (hl : (d:ℝ) ≤ L₀*(j:ℝ)^b₀)
    (V : Word A (j^2) → Direction)
    (hz : StatisticalMechanics.move p (box (j^2)) ⊆ domain m j) :
    Reading hc Q P N k d p (exp ((H+2)*j)) (exp (-M*j)) (exp (6*α*j))
      (Relay.center Q ((Truncate.cut k (exp (σ*j)) ∘ V) ∘ crop hz)) := by
  have h₁ := direct (hc := hc) (P := P) h hd hD ht hs hδ hδ' hγ hγ' he he' hσ V hz
  refine reading h hσ h₁ ?_ ?_ (ha.small d hl)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha.short (by norm_num : (0:ℝ) ≤ 3))
      (Real.exp_pos _).le).trans ha.cap
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha.short he).trans
    (le_add_of_nonneg_left (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ha.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
