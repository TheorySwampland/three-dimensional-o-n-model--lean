module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Overlap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A bulk estimate that allows different functions for the signal
and for the local proxy. Only the proxy must have finite overlap.
The error term is the squared change of their difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Finset
open scoped Classical

variable {X I : Type} [Fintype X] (w : X → ℝ) {D c : ℝ} (f g : X → ℝ)

theorem square (hw : ∀ x, 0 < w x) (D : ℝ) :
    2 * D * pair w f g ≤ pair w f f + D^2 * pair w g g := by
  unfold pair
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  linarith only [mul_nonneg (hw x).le (sq_nonneg (f x - D * g x))]

variable (J : Finset I) (e : I → Equiv.Perm X) (R : I → I → Prop)

def energy (g : X → ℝ) := ∑ i ∈ J, cost w (e i) g

theorem gradient (hw : ∀ x, 0 < w x) (he : ∀ i, Function.Involutive (e i))
    (hc : 0 ≤ c) (h : ∀ i ∈ J, ∀ x, c * w x ≤ w (e i x))
    (hs : ∀ i j, R i j → R j i)
    (ho : ∀ i ∈ J, ∀ j ∈ J, ¬ R i j → ∀ x, score w (e j) f (e i x) = score w (e j) f x)
    (hd : 0 < D) (hD : ∀ i ∈ J, ((J.filter (R i)).card:ℝ) ≤ D) :
    c / (1+c) * energy w J e g - energy w J e (f-g) ≤ 2 * D * pair w g g := by
  let T := fun i => score w (e i) f
  have hb : c / (1+c) * energy w J e g - energy w J e (f-g) ≤
      4 * pair w (∑ i ∈ J, T i) g - 2 * ∑ i ∈ J, pair w (T i) (T i) := by
    rw [pair_sum,energy,energy,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum fun i hi => bound w _ f g (he i) hw hc (h i hi)
  have ht := overlap w J T R hw hs
    (fun i hi j hj hij => annihilate w _ f _ (he i) (ho i hi j hj hij)) hD
  refine hb.trans ((mul_le_mul_iff_right₀ hd).mp ?_)
  linarith only [ht,square w (∑ i ∈ J, T i) g hw D]

theorem centered (hw : ∀ x, 0 < w x) (he : ∀ i, Function.Involutive (e i))
    (hc : 0 ≤ c) (h : ∀ i ∈ J, ∀ x, c * w x ≤ w (e i x))
    (hs : ∀ i j, R i j → R j i)
    (ho : ∀ i ∈ J, ∀ j ∈ J, ¬ R i j → ∀ x, score w (e j) f (e i x) = score w (e j) f x)
    (hd : 0 < D) (hD : ∀ i ∈ J, ((J.filter (R i)).card:ℝ) ≤ D) (u : ℝ) :
    c / (1+c) * energy w J e g - energy w J e (f-g) ≤
      2 * D * ∑ x, w x * (g x-u)^2 := by
  have h₁ (i : I) : change (e i) (fun x => g x-u) = change (e i) g := by
    ext x
    simp [change]
  have h₂ (i : I) : change (e i) (f - fun x => g x-u) = change (e i) (f-g) := by
    ext x
    simp only [change,Pi.sub_apply]
    ring
  simpa only [energy,cost,h₁,h₂,pair,sq] using
    gradient w f (fun x => g x-u) J e R hw he hc h hs ho hd hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
