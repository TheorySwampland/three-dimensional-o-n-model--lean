module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translation estimate at the same detector argument for
every sufficiently long truncation of the common row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Residual (view atOffset unitScale unit_positive unit_length unit_power remap)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}


open Word.Arm (Sampling)
open Jet (Solvers Fields Laws)
open Actual.Stream (Offers difference Origin Resource)
open Residual (unit_exact)

variable [l.NeBot] [CompleteSpace X]
    {V : Model Q Δ m A} {ρ : ℝ}
    {u : ∀ t, Sampling X (t+1)}
    {Y : Fields X (fun s => chain Z (a s))} {H : Laws A X S}
    {b : Solvers (fun s => chain Z (a s)) S X}
    (h : Linked l w n V.K V.q κ D P (layers Z))


open Offset
open Residual (slot on_slice)
open NonGaussian
open Real (exp)
open Translate (place)
local notation "τ" => StatisticalMechanics.move


variable {α : ℕ → ℝ}

def Fixed (l : Filter ℕ) (α : ℕ → ℝ) (D : Detector A X)
    (P Q : ℕ → ℤ → Letters A) (χ : ∀ j, ℕ → X → Reverse.Row A (S j)) : Prop :=
  ∀ i : Position l α, (∀ᶠ s in l, Homogeneous (P s (i.val s)) ∧ Homogeneous (Q s (i.val s))) ∧
    ∀ N : ℕ, ∀ᶠ n in atTop, ∀ B : ℕ, ∀ᶠ s in l,
      let L := length (unitScale α) s
      let j := move (i.val s) s
      let F := ∑ k ∈ range n, χ j k (D.read (P s (i.val s))-D.read (Q s (i.val s)))
      ∀ M ≤ room B L, ∀ t ∈ box (spread B L), ∀ (ht : τ t (box M) ⊆ box (S j))
        (h₀ : τ 0 (box M) ⊆ box (S j)) (f : Reverse.Test A M), (∀ x, |f x| ≤ 1) →
          |F (place ht f) - F (place h₀ f)| ≤ α s^N

omit [l.NeBot] in
theorem back (ha : PositiveScale l α) (N : ℕ) :
    ∀ᶠ s in l, gain (-((64*N:ℕ):ℝ)) (length (unitScale α) s) ≤ α s^N := by
  filter_upwards [ha.pos,(unit_positive ha).pos] with s hs ht
  rw [← unit_exact hs N,gain,← Real.log_le_log_iff (Real.exp_pos _) (pow_pos ht _),
    Real.log_exp,Real.log_pow,neg_mul]
  have h₁ := Nat.le_ceil (window (unitScale α) s)
  unfold length
  unfold window at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (64*N)),
    Nat.cast_nonneg (α := ℝ) (64*N)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
