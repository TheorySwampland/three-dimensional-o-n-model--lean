module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Opposite orientations of the two one-sided trials give the
signed comparison of full likelihood ratios, retaining every layer
on both words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Meet.Reading (project)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A]
    {p q : Letters A} {f g : ∀ k, Word A k → ℝ} {a m r n R : ℕ} {θ D η E : ℝ}
    {F : Word A R → ℝ}

/-- Both records have bounded local ratios. The full ratio is only
used in the direction fixed by the order of the two marginals. -/
def Signed (p q : Letters A) (m r n R : ℕ) (D θ : ℝ) (F : Word A R → ℝ) (η E : ℝ) : Prop :=
  Guarded (entries p (box R)) (entries q (box R))
    (project (S := box R \ box r) sdiff_subset) D (Within p q m n θ)
    (fun x => Real.log (entries p (box R) x / entries q (box R) x) - F x) η E

theorem Signed.swap (h : Signed p q m r n R D θ F η E) :
    Signed q p m r n R D θ (fun x => -F x) η E := by
  refine (Guarded.swap h).change (fun _ hx => Within.swap hx) ?_
  intro x z _ _ _ hx
  dsimp only at hx ⊢
  have he (y : Word A R) : Real.log (entries q (box R) y / entries p (box R) y) =
      -Real.log (entries p (box R) y / entries q (box R) y) := by rw [← inv_div, Real.log_inv]
  rw [he, he]
  linarith only [hx]

theorem Signed.replace (h : Signed p q m r n R D θ F η E) {H : Word A R → ℝ}
    (hH : ∀ x z : Word A R, project (S := box R \ box r) sdiff_subset x = project sdiff_subset z →
      F x - F z = H x - H z) :
    Signed p q m r n R D θ H η E := by
  refine Guarded.change h (fun _ hx => hx) ?_
  intro x z hx _ _ he
  linarith only [he, hH x z hx]

variable [MeasurableSingletonClass A]

theorem Trial.signed {ε ε' : ℝ} (hf : Trial p f a m r n R ε) (hg : Trial q g a m r n R ε')
    (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hroom : n + m ≤ R) (hD : 1 ≤ D) (hθ : 0 ≤ θ) :
    Signed p q m r n R D θ (fun x => windowField f a n x - windowField g a n x)
      (ε + ε') (D * Real.exp θ * (ε + ε')) := by
  intro ξ hξ hu
  have hd : 0 ≤ D := zero_le_one.trans hD
  have h₁ : D ≤ D * Real.exp θ := le_mul_of_one_le_right hd (Real.one_le_exp hθ)
  have h₂ := hD.trans h₁
  have hq' := hg _ h₂ ξ hξ.nonneg hξ.common
    (fun z => (hξ.right z).trans (mul_le_mul_of_nonneg_right h₁ (hq _ _).le))
    (local_rows hP hp hq hroom hd hξ.left (fun x z hx => (hu x z hx).1))
  have hp' := hf _ h₂ (fun x z => ξ z x) hξ.swap.nonneg hξ.swap.common
    (fun z => (hξ.swap.right z).trans (mul_le_mul_of_nonneg_right h₁ (hp _ _).le))
    (local_rows hQ hq hp hroom hd hξ.swap.left (fun x z hx => (hu z x hx).2.swap))
  rw [mul_add, add_comm (_ * ε)]
  refine le_trans (pairCost_union hξ.nonneg ?_) (add_le_add hq' hp')
  intro x z _ hx
  dsimp only at hx ⊢
  rw [Real.log_div (hp _ x).ne' (hq _ x).ne',
    Real.log_div (hp _ z).ne' (hq _ z).ne'] at hx
  rw [Real.log_div (hq _ x).ne' (hq _ z).ne',
    Real.log_div (hp _ z).ne' (hp _ x).ne']
  by_contra! h
  linarith only [hx, h.1, h.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
