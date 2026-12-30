module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Build
import Mathlib.Tactic.Linarith

/-! Combine the signed reading on every layer with the common sequence of mirror estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Source

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Real (log exp sqrt)
open Trace (close_to_zero log_large)
open Shape (Physics Request Stock allowance cutoff extra)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {B J m ℓ r n R a b : ℕ} {C c d y u ε : ℝ} {p q : Letters A}
    {f g : ∀ t, Word A t → ℝ} {P : Physics} {s : Request P B y u ε} {r₀ : ℕ}
    {β : Group3 →* Equiv.Perm A} {t t' : Meter} {x : Layer A}

open Carrier.Feedback (summed Modulo)
open Meet.Reading (record)
open Carrier.Spin (carryWord)

open Stress.Fixed.Construction.Mesh.Root.Block (width)

/-- The window of the final conclusion, at one distance and one pair of laws. -/
def Claim (p q : Letters A) (B : ℕ) (y u ε d : ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → τ+ε ≤ y/10 →
    let r := ⌊d^(-y)⌋₊
    let R := r+4*⌊d^(-u)⌋₊
    Thin p q r R (ringEvent p q r R (d^(τ+ε)/4)) (d^τ/2) (d^(5*(B:ℝ)))

/-- Input supplied by a single translate. The original potentials are
kept until the one-sided likelihood estimates have been applied. -/
structure Evidence (v : Parameters) (β : Group3 →* Equiv.Perm A)
    (t t' : Meter) (a b J : ℕ) (c C D : ℝ) (x : Layer A) : Prop where
  base : Input v β x
  close : distance 2 a x.p x.q ≤ v.d
  history : History x.p x.q D J v.d
  tested : ∃ f g : ∀ r, Word A r → ℝ, t.offers x.p f ∧ t'.offers x.q g ∧
    Known β x.p x.q f g b c C v.d

/-- Arrival at the requested thin ring after the fixed number of logarithmic jumps. -/
theorem resolve (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (s : Request P B y u ε) (t t' : Meter) (a b J : ℕ) (hc : 0 < c) (hC : 1 ≤ C) {D : ℝ}
    (hD : P.cost ≤ D) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {r₀ M : ℕ} {β : Group3 →* Equiv.Perm A} {z : Shape.Grid s.K s.n}
      (h : Stock A s r₀ d), Shape.Ground z P.gain y u s.c d (localSize t t' d) →
      d^(-(1/5000:ℝ)) ≤ width M → (width M:ℝ) ≤ d^(-(1/2500:ℝ)) →
      ∀ Z : ℕ → Layer A, (∀ i ≤ s.n, Evidence h.params β t t' a b J c C D (Z i)) →
      (∀ i < s.n, Nonempty (Passage h.params M (Z i) (Z (i+1)))) →
      Claim (Z 0).p (Z 0).q B y u ε d := by
  obtain ⟨δ,hδ,hend⟩ := Stage.finish (K := s.K) P.pos (by linarith only [P.low])
    s.slack P.nonneg s.order
  filter_upwards [close_to_zero hδ,trunc_grows 1,common A t t' s.order a b hc hC,
    build A s hD J] with d hd ht h₁ h₂ r₀ M β z h hg hl hw Z hz hp
  have ht' := (local_size t t' ht).1
  have hb := h.board hg hl hw
  have hf (i : ℕ) (hi : i ≤ s.n) :
      ∃ F : Frame h.params β (Z i) (localSize t t' d) (2*Shape.radius d) (8*Shape.radius d)
        (cutoff B d), F.SignedRing ⌊d^(-y)⌋₊ (⌊d^(-y)⌋₊ + 2*⌊d^(-u)⌋₊) (⌊d^(-y)⌋₊ + 4*⌊d^(-u)⌋₊) := by
    have h' := hz i hi
    obtain ⟨f,g,hf,hg',he⟩ := h'.tested
    exact h₂ h hg (by omega) h'.base h'.history (h₁ h'.base hf hg' h'.close he)
  let F := fun i hi => (hf i hi).choose
  have hr := Shape.Ground.region (v := h.params) hg s.ζ hb
  intro τ hτ hτ'
  exact hend (v := h.params) rfl rfl hd.2.le (Z := Z) (h.course hb)
    (h.plan hb) hr F hp ((hf 0 (Nat.zero_le _)).choose_spec) τ hτ
    (by linarith only [s.small,s.slack,hτ,hτ'])

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
