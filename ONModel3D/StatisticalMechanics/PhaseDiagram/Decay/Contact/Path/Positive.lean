module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Link

/-! Products of chains between nonnegative windows preserve nonnegative tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Bridge.Graph I E}

/-- Tables with nonnegative real values. -/
def IsNonneg (F : Table I) : Prop := ∀ q, Inside q → 0 ≤ (F.val q).re ∧ (F.val q).im = 0

/-- Operators which preserve them. -/
def IsPositive (P : chains g) : Prop := ∀ F : Table I, IsNonneg F → IsNonneg (P.val F)

variable {F : Table I} {P Q : chains g}

theorem carry_nonneg (hF : IsNonneg F) (a b : I) (q : I → ℝ) :
    0 ≤ (carry g a b F.val q).re ∧ (carry g a b F.val q).im = 0 := by
  have hi := (tgood F).integrable g a b q
  have h1 := integral_re hi
  have h2 := integral_im hi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1 h2
  rw [carry, ← h1, ← h2]
  refine ⟨integral_nonneg_of_ae ((trace_inside g a b q).mono fun r hr => (hF r hr.1).1), ?_⟩
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))
    ((trace_inside g a b q).mono fun r hr => (hF r hr.1).2), integral_zero]

theorem positive_link {φ ψ : I → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) :
    IsPositive (link g φ ψ) := by
  intro F hF q _
  have h (a b : I) := carry_nonneg (g := g) hF a b q
  have he : ((link g φ ψ).val F).val q =
      ((∑ a, ∑ b, φ a * ψ b * (carry g a b F.val q).re : ℝ) : ℂ) := by
    rw [link_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
    exact Complex.ext rfl (h a b).2
  rw [he, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hφ a) (hψ b)) (h a b).1, rfl⟩

theorem IsPositive.mul (hP : IsPositive P) (hQ : IsPositive Q) : IsPositive (P * Q) :=
  fun F hF => hP _ (hQ F hF)

theorem positive_one : IsPositive (1 : chains g) := fun _ hF => hF

theorem IsPositive.pow (hP : IsPositive P) (n : ℕ) : IsPositive (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact positive_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem IsPositive.mass (hP : IsPositive P) (hF : IsNonneg F) :
    0 ≤ (Path.mass F P).re ∧ (Path.mass F P).im = 0 := hP F hF 1 ⟨zero_le_one, le_rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
