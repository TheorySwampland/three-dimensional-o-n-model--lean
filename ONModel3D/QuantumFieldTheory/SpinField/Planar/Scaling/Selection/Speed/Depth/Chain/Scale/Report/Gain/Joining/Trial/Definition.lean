module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Payment

/-! One-sided trials with an integral bound on the entire positive part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Filter Reference
open Recovery.Letter (Word)
open Reflect (windowField)
open Reflect.Trial (Admissible payment payment_mono excess)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A]
    {p : Letters A} {f : ∀ s, Word A s → ℝ}
    {L m r n R M : ℕ} {η ε : ℝ}

/-- Uncapped difference of the field increment and the log ratio. -/
def defect (p : Letters A) (f : ∀ s, Word A s → ℝ) (L n : ℕ) (x z : Word A R) : ℝ :=
  windowField f (3*L) n x - windowField f (3*L) n z -
    Real.log (entries p (box R) x / entries p (box R) z)

/-- Keep the whole positive part through the induction over scales. -/
def Strong (p : Letters A) (f : ∀ s, Word A s → ℝ) (L m r n R : ℕ) (η : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ξ : Word A R → Word A R → ℝ, Admissible p m r n D ξ →
    payment ξ (fun x z => max 0 (defect p f L n x z)) ≤ D*η

/-- Geometry preserved by the transfer between consecutive levels. -/
def Large (p : Letters A) (f : ∀ s, Word A s → ℝ) (L M R : ℕ) (η : ℝ) : Prop :=
  Strong p f L (M*L^4) (2*R) (3*R+2*L) (8*R) η

/-- A bound at every sufficiently large scale, with fixed constants. -/
def Whole (p : Letters A) (f : ∀ s, Word A s → ℝ) (M C₀ L₀ : ℕ)
    (K : ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ L : ℕ, L₀ ≤ L → ∀ R : ℕ, C₀*L^4 ≤ R →
    Large p f L M R (K*(1+(R:ℝ))^k*Real.exp (-(c*L)))

/-- Form used by the stationary comparison near the end of the proof. -/
def Profile (p : Letters A) (f : ∀ s, Word A s → ℝ) (C : ℝ) (J : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ m r n R : ℕ, C*(L:ℝ)^4 ≤ m → r+2*m+2*L ≤ n → n+m ≤ R →
    Reflect.Trial p f (3*L) m r n R (C*(1+(R:ℝ))^J*Real.exp (-(c*L)))

theorem Strong.mono (h : Strong p f L m r n R η) (he : η ≤ ε) : Strong p f L m r n R ε :=
  fun D hd ξ hξ => (h D hd ξ hξ).trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans hd))

theorem Strong.trial [MeasurableSingletonClass A] (h : Strong p f L m r n R η)
    (he : 0 < ε) (hη : η ≤ ε^2) : Reflect.Trial p f (3*L) m r n R ε := by
  intro D hd ξ hξ ho hz hr
  have ha : Admissible p m r n D ξ :=
    ⟨hξ,fun x z hx => Reflect.Trial.outer_letters (ho x z hx),hz,hr⟩
  refine ha.markov (zero_le_one.trans hd) he (defect p f L n) ?_
  refine (payment_mono hξ ?_).trans (h.mono hη D hd ξ ha)
  exact fun _ _ _ => max_le_max le_rfl (min_le_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
