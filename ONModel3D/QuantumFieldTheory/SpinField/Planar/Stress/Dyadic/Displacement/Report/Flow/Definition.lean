module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Real symmetric contraction semigroups on bounded tests
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow

open MeasureTheory Gap.Report

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {a b t u : ℝ}

def energy (μ : Measure Ω) (f : Ω → ℝ) : ℝ := ∫ x, f x ^ 2 ∂μ

theorem energy_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ energy μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem square (hf : Test f a) : Test (fun x => f x ^ 2) (a^2) := by
  simpa only [sq] using hf.mul hf

theorem difference (hf : Test f a) (hg : Test g b) : Test (f-g) (a+b) :=
  ⟨hf.1.sub hg.1, fun x => (abs_sub _ _).trans (add_le_add (hf.2 x) (hg.2 x))⟩

theorem energy_bound (hf : Test f a) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    energy μ f ≤ a^2 :=
  (le_abs_self _).trans ((square hf).mean μ)

/-- Symmetric Markov evolution. The identities are only required on
bounded measurable tests and at nonnegative real times. -/
structure Evolution (μ : Measure Ω) where
  act : ℝ → (Ω → ℝ) → Ω → ℝ
  test : ∀ {a t : ℝ} {f}, 0 ≤ t → Test f a → Test (act t f) a
  zero : ∀ {a f}, Test f a → act 0 f = f
  add : ∀ {a t u : ℝ} {f}, 0 ≤ t → 0 ≤ u → Test f a → act (t + u) f = act t (act u f)
  sub : ∀ {a b t : ℝ} {f g}, 0 ≤ t → Test f a → Test g b →
    act t (f-g) = act t f - act t g
  contract : ∀ {a t : ℝ} {f}, 0 ≤ t → Test f a → energy μ (act t f) ≤ energy μ f
  symmetry : ∀ {a b t : ℝ} {f g}, 0 ≤ t → Test f a → Test g b →
    (∫ x, f x * act t g x ∂μ) = ∫ x, act t f x * g x ∂μ

theorem polarize (hf : Test f a) (hg : Test g b) :
    energy μ (f-g) = energy μ f + energy μ g - 2 * (∫ x, f x * g x ∂μ) := by
  have he (x : Ω) : (f-g) x ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := by
    rw [Pi.sub_apply]
    ring
  have hi := (square hf).integrable μ
  have hj := (square hg).integrable μ
  unfold energy
  simp_rw [he]
  rw [integral_sub (hi.fun_add hj) (((hf.mul hg).integrable μ).const_mul 2),
    integral_add hi hj, integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow
end
