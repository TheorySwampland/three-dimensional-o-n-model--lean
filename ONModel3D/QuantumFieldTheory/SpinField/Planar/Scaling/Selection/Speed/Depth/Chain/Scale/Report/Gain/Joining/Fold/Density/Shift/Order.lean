module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the position and both crop proofs as arguments until after interpolation. An arbitrary exponential error then survives finite sums and coefficient extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Finset Reference Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (crop display)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Actual.Update.Ring (Step input moment_iff input_two input_le)
open Actual.Update.Power (Form Pair vary_form centralMap applyTo)
open Actual.Reverse (normAt Test Row)
open Fold.Potential (mixed)
open Real (exp)
open scoped Classical Topology

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m M N a : ℕ} {q z : Letters A} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ D : ℝ} {u : Site}
open Fold.Potential.Posterior (norm_sum norm_scale)
open Fold.Potential.Posterior.Paid (norm_add)
open Actual.Update.Power (extract weight)
variable {X : Type} [NormedAddCommGroup X] {B : ℝ} {L : ℕ → ℝ} {l : Filter ℕ}
    {R S : ℕ → ℕ} {p : ℕ → ℕ → Letters A}

abbrev Reading (A X : Type) (m a : ℕ) :=
  ℕ → X → ℕ → ∀ (M : ℕ) (u : Site),
    τ (width m • u) (box (combine M m)) ⊆ box (combine (a*M) m) →
    τ u (box M) ⊆ box (a*M) → Test A (a*M)

def Precise (l : Filter ℕ) (R : ℕ → ℕ) (p : ℕ → ℕ → Letters A) (L : ℕ → ℝ)
    (B : ℝ) (k : ℕ) (f : Reading A X m a) : Prop :=
  ∀ E : ℝ, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
    ∀ M : ℕ, L s^2 ≤ M → ∀ u ∈ box M, ∀ hf hg,
      normAt (p s (i+1)) k (f s x i M u hf hg) ≤ exp (-(E*L s))

theorem absorb {C E t : ℝ} (h : C ≤ t) :
    C*exp (-((E+1)*t)) ≤ exp (-(E*t)) := by
  refine (mul_le_mul_of_nonneg_right (h.trans (by linarith only [Real.add_one_le_exp t] : t ≤ exp t))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

variable (hL : Tendsto L l atTop) (hk : 0 < k) {f g : Reading A X m a}

include hL hk

theorem Precise.add (hf : Precise l R p L B k f) (hg : Precise l R p L B k g) :
    Precise l R p L B k (fun s x i M u j t => f s x i M u j t + g s x i M u j t) := by
  intro E
  filter_upwards [hL.eventually_ge_atTop 2,hf (E+1),hg (E+1)]
    with s h₂ h₁ h₀ x hx i hi M hM u hu j t
  exact (norm_add _ hk _ _).trans ((add_le_add (h₁ x hx i hi M hM u hu j t)
    (h₀ x hx i hi M hM u hu j t)).trans (by rw [← two_mul]; exact absorb h₂))

theorem Precise.scale (hf : Precise l R p L B k f) (c : ℝ) :
    Precise l R p L B k (fun s x i M u j t => c • f s x i M u j t) := by
  intro E
  filter_upwards [hL.eventually_ge_atTop |c|,hf (E+1)] with s h₁ h₀ x hx i hi M hM u hu j t
  rw [norm_scale _ hk]
  exact (mul_le_mul_of_nonneg_left (h₀ x hx i hi M hM u hu j t) (abs_nonneg _)).trans (absorb h₁)

theorem Precise.sum {I : Type} (w : Finset I) {F : I → Reading A X m a}
    (h : ∀ j ∈ w, Precise l R p L B k (F j)) :
    Precise l R p L B k (fun s x i M u j t => ∑ l ∈ w, F l s x i M u j t) := by
  intro E
  filter_upwards [hL.eventually_ge_atTop w.card,
    (eventually_all_finset w).mpr fun j hj => h j hj (E+1)]
    with s h₁ h₀ x hx i hi M hM u hu j t
  refine (norm_sum _ hk _ _).trans ((sum_le_card_nsmul _ _ (exp (-((E+1)*L s))) ?_).trans ?_)
  · intro l hl
    exact h₀ l hl x hx i hi M hM u hu j t
  rw [nsmul_eq_mul]
  exact absorb h₁

set_option maxHeartbeats 560000 in
theorem Precise.extract {F : ℝ → Reading A X m a}
    (h : ∀ t, Precise l R p L B k (F t)) (n j : ℕ) :
    Precise l R p L B k (fun s x i M u j' t =>
      Update.Power.extract n j (fun z => F z s x i M u j' t)) :=
  Precise.sum hL hk (range (n+1))
    (F := fun a s x i M u j' t => Update.Power.weight n j a • F a s x i M u j' t)
    (fun a _ => (h a).scale hL hk _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
