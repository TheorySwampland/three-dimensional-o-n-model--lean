module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Witness
import Mathlib.Tactic.Ring

/-! Recover the finite conditional variation from a reading
that determines the tested coordinate. The witness is used one
row at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory
open Raw (Reading)
open Trace (conditional)

namespace Physical

variable {Ω X Y Z A : Type} [MeasurableSpace Ω] [Fintype A]
    {μ ν : Measure Ω} {p q : A → ℝ}

theorem dual [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : Reading Ω) (a : Ω → A)
    (hm : ∀ t : A → ℝ, Measurable (fun x => t (a x)))
    (ha : ∀ x y, u.view x = u.view y → a x = a y)
    (hp : ∀ t : A → ℝ, (∫ x, t (a x) ∂μ) = ∑ i, p i * t i)
    (hq : ∀ t : A → ℝ, (∫ x, t (a x) ∂ν) = ∑ i, q i * t i) :
    ∑ i, |p i - q i| ≤ 2 * u.distance μ ν := by
  let t : A → ℝ := fun i => if q i ≤ p i then 1 else 0
  have ht : Bounded (fun x => t (a x)) :=
    ⟨hm t,fun _ => by unfold t; split <;> norm_num,fun _ => by unfold t; split <;> norm_num⟩
  have hv := u.compare (μ := μ) (ν := ν) _ ht (fun x y he => congrArg t (ha _ _ he))
  rw [hp t,hq t] at hv
  have h₁ := hp (fun _ => 1)
  have h₂ := hq (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h₁ h₂
  have he (i) : |p i - q i| = 2*(p i*t i-q i*t i) + (q i-p i) := by
    unfold t
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]
    ring
  simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,← h₁,← h₂,sub_self,add_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hv) (by norm_num)

variable [Fintype X] {r : Ω → X} {w : X → ℝ}
    {f : X → Y} {a : X → A} {g : Y → Z}

theorem dual_cost [IsFiniteMeasure μ] (h : Display μ r w)
    (u : Reading Ω) (ha : ∀ x y, u.view x = u.view y → a (r x) = a (r y))
    (P Q : Ω → Measure Ω) [∀ x, IsProbabilityMeasure (P x)] [∀ x, IsProbabilityMeasure (Q x)]
    (hb : Bounded (fun x => u.distance (P x) (Q x)))
    (hp : ∀ x, P x = Frontier.slice μ r f (f (r x)))
    (hq : ∀ x, Q x = Frontier.slice μ r (g ∘ f) (g (f (r x)))) :
    Trace.cost univ w f a g ≤ 2 * (∫ x, u.distance (P x) (Q x) ∂μ) := by
  let d (x : X) := ∑ b, |conditional univ w f a (f x) b -
    conditional univ w (g ∘ f) a (g (f x)) b|
  rw [← integral_const_mul]
  refine (h.law d).symm.le.trans (integral_mono_of_nonneg
    (.of_forall fun _ => sum_nonneg (fun _ _ => abs_nonneg _))
    ((hb.integrable μ).const_mul _) (.of_forall fun x => ?_))
  exact dual u (a ∘ r) (fun t => h.measurable (t ∘ a)) ha
    (p := conditional univ w f a (f (r x)))
    (q := conditional univ w (g ∘ f) a (g (f (r x))))
    (μ := P x) (ν := Q x) (fun t => by rw [hp]; exact h.row _ _ _ t)
    (fun t => by rw [hq]; exact h.row _ _ _ t)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
