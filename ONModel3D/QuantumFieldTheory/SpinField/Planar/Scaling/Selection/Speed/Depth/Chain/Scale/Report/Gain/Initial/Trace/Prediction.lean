module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Conditional
import Mathlib.Tactic.Linarith

/-! A predictor based on the shorter record controls the mean discrepancy of the two conditional rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset
open scoped Classical

variable {X Y Z A : Type} {S : Finset X} {p : X → ℝ}
    {f : X → Y} {a : X → A} {g : Y → Z} {ε : ℝ}

def Predicts (S : Finset X) (p : X → ℝ) (f : X → Y) (a : X → A)
    (b : A) (k : Y → ℝ) (ε : ℝ) : Prop :=
  ∀ φ : Y → ℝ, (∀ y, |φ y| ≤ 1) →
    |∑ x ∈ S, p x * (((if a x = b then 1 else 0) - k (f x)) * φ (f x))| ≤ ε

theorem Predicts.map {b : A} {k : Z → ℝ}
    (h : Predicts S p f a b (k ∘ g) ε) : Predicts S p (g ∘ f) a b k ε :=
  fun φ hφ => h (φ ∘ g) (fun _ => hφ _)

theorem Predicts.bound {b : A} {k : Y → ℝ} (h : Predicts S p f a b k ε)
    (hp : ∀ x ∈ S, 0 < p x) :
    ∑ x ∈ S, p x * |conditional S p f a (f x) b - k (f x)| ≤ ε := by
  let δ := fun y => conditional S p f a y b - k y
  let φ := fun y => if 0 ≤ δ y then (1:ℝ) else -1
  have hu : ∀ y, |φ y| ≤ 1 := by intro y; unfold φ; split <;> simp
  have he (y) : |δ y| = δ y * φ y := by
    unfold φ
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  refine le_trans ?_ ((le_abs_self _).trans (h φ hu))
  change (∑ x ∈ S, p x * |δ (f x)|) ≤ _
  simp only [he]
  unfold δ
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  exact le_of_eq (congrArg (· - _) (condition_one hp f a b φ))

variable [Fintype A]

def cost (S : Finset X) (p : X → ℝ) (f : X → Y) (a : X → A) (g : Y → Z) : ℝ :=
  ∑ x ∈ S, p x * ∑ b, |conditional S p f a (f x) b -
    conditional S p (g ∘ f) a (g (f x)) b|

theorem cost_le (hp : ∀ x ∈ S, 0 < p x)
    (h : ∀ b, ∃ k : Z → ℝ, Predicts S p f a b (k ∘ g) ε) :
    cost S p f a g ≤ Fintype.card A * (2*ε) := by
  unfold cost
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 2*ε) ?_).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])
  intro b _
  obtain ⟨k,hk⟩ := h b
  refine le_trans ?_ ((add_le_add (hk.bound hp) (hk.map.bound hp)).trans_eq (two_mul _).symm)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp x hx).le
  rw [abs_sub_comm (conditional S p (g ∘ f) a ((g ∘ f) x) b)]
  exact abs_sub_le _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
