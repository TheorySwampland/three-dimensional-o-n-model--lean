module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Pair
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity

/-! The degree used to charge a coefficient is the sum of the Taylor order and the occupied support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {k i d e l n : ℕ} {E A B C R : ℝ} {x y z w : ℂ}
    {f g f' g' : ℂ → ℂ}

structure Series (k d : ℕ) (E A R : ℝ) (f g : ℂ → ℂ) : Prop where
  nonneg : 0 ≤ A
  first : AnalyticAt ℂ f 0
  second : AnalyticAt ℂ g 0
  bound : ∀ i, d+i ≤ k → Pair E (A*R^(d+i)) (coeff f i) (coeff g i)

theorem Series.mono (h : Series k d E A R f g) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hab : A ≤ B) : Series k d E B R f g :=
  ⟨h.nonneg.trans hab,h.first,h.second,fun i hi =>
    (h.bound i hi).mono he (mul_le_mul_of_nonneg_right hab (by positivity))⟩

theorem Series.lower (h : Series k d E A R f g) (hl : l ≤ k) : Series l d E A R f g :=
  ⟨h.nonneg,h.first,h.second,fun i hi => h.bound i (hi.trans hl)⟩

theorem Series.sub (h : Series k d E A R f g) (h' : Series k d E B R f' g') :
    Series k d E (A+B) R (f-f') (g-g') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,h.first.sub h'.first,h.second.sub h'.second,
    fun i hi => ?_⟩
  rw [coeff_sub h.first h'.first,coeff_sub h.second h'.second,add_mul]
  exact (h.bound i hi).sub (h'.bound i hi)

theorem coeff_sum {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ j ∈ s, AnalyticAt ℂ (F j) 0) (i : ℕ) :
    coeff (∑ j ∈ s, F j) i = ∑ j ∈ s, coeff (F j) i := by
  unfold coeff
  rw [iteratedDeriv_sum (fun j hj => (h j hj).contDiffAt),Finset.mul_sum]

theorem Series.sum {ι : Type*} {s : Finset ι} {F G : ι → ℂ → ℂ} (ha : 0 ≤ A)
    (h : ∀ j ∈ s, Series k d E A R (F j) (G j)) :
    Series k d E (s.card*A) R (∑ j ∈ s, F j) (∑ j ∈ s, G j) := by
  have hf := fun j hj => (h j hj).first
  have hg := fun j hj => (h j hj).second
  refine ⟨by positivity,analyticAt_sum _ hf,analyticAt_sum _ hg,fun i hi => ?_⟩
  rw [coeff_sum hf,coeff_sum hg,mul_assoc]
  exact Pair.sum fun j hj => (h j hj).bound i hi

theorem Series.zero (he : 0 ≤ E) (ha : 0 ≤ A) (hr : 0 ≤ R) :
    Series k d E A R (fun _ => 0) (fun _ => 0) := by
  refine ⟨ha,analyticAt_const,analyticAt_const,fun i _ => ?_⟩
  have hz : coeff (fun _ => 0) i = 0 := by simp [coeff]
  rw [hz]
  exact Pair.zero he (by positivity)

theorem Series.one (he : 0 ≤ E) (hr : 0 ≤ R) :
    Series k 0 E 1 R (fun _ => 1) (fun _ => 1) := by
  refine ⟨zero_le_one,analyticAt_const,analyticAt_const,fun i _ => ?_⟩
  have ho : coeff (fun _ => 1) i = if i = 0 then 1 else 0 := by
    simpa only [pow_zero] using Attach.power_coeff i 0
  rw [ho]
  split
  · subst i
    simpa only [zero_add,pow_zero,mul_one] using
      (⟨by simp,by simp,by simpa using he⟩ : Pair E 1 1 1)
  exact Pair.zero he (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
