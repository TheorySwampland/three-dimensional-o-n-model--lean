module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Graph

/-! Coordinate calculus in the positive leaf orthant. All coordinate
derivatives use the original radius, including the two factors of a
strand varied by the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [DecidableEq E] {T : Side E → ℝ} {i : Side E} {f g : (Side E → ℝ) → ℝ}
  {a b : ℝ}

def HasPartial (f : (Side E → ℝ) → ℝ) (a : ℝ) (T : Side E → ℝ) (i : Side E) : Prop :=
  HasDerivAt (fun r => f (Function.update T i r)) a (T i)

theorem HasPartial.eq (hf : HasPartial f a T i) : partialD f T i = a :=
  HasDerivAt.deriv hf

theorem HasPartial.value (hf : HasPartial f a T i) (e : a = b) : HasPartial f b T i :=
  e ▸ hf

theorem HasPartial.congr (hf : HasPartial f a T i) (hT : Pos T)
    (h : ∀ R, Pos R → g R = f R) : HasPartial g a T i := by
  refine HasDerivAt.congr_of_eventuallyEq hf ?_
  filter_upwards [lt_mem_nhds (hT i)] with r hr
  exact h _ (hT.update i hr)

theorem HasPartial.add (hf : HasPartial f a T i) (hg : HasPartial g b T i) :
    HasPartial (fun R => f R + g R) (a+b) T i := HasDerivAt.add hf hg

theorem HasPartial.sub (hf : HasPartial f a T i) (hg : HasPartial g b T i) :
    HasPartial (fun R => f R - g R) (a-b) T i := HasDerivAt.sub hf hg

theorem HasPartial.mul (hf : HasPartial f a T i) (hg : HasPartial g b T i) :
    HasPartial (fun R => f R * g R) (a * g T + f T * b) T i := by
  exact (HasDerivAt.mul hf hg).congr_deriv (by rw [Function.update_eq_self])

theorem HasPartial.div (hf : HasPartial f a T i) (hg : HasPartial g b T i) (h : g T ≠ 0) :
    HasPartial (fun R => f R / g R) ((a * g T - f T * b) / g T ^ 2) T i := by
  unfold HasPartial at *
  exact (hf.div hg (by simpa using h)).congr_deriv (by rw [Function.update_eq_self])

theorem HasPartial.const_mul (hf : HasPartial f a T i) (b : ℝ) :
    HasPartial (fun R => b * f R) (b * a) T i := HasDerivAt.const_mul b hf

theorem HasPartial.exp (hf : HasPartial f a T i) :
    HasPartial (fun R => Real.exp (f R)) (Real.exp (f T) * a) T i := by
  exact (HasDerivAt.exp hf).congr_deriv (by rw [Function.update_eq_self])

theorem partial_const (a : ℝ) (T : Side E → ℝ) (i : Side E) :
    HasPartial (fun _ => a) 0 T i := hasDerivAt_const (T i) a

theorem partial_coordinate (T : Side E → ℝ) (i : Side E) :
    HasPartial (fun R => R i) 1 T i := by
  unfold HasPartial
  simpa only [Function.update_self] using (hasDerivAt_id' (T i))

theorem partial_sum [Fintype E] {f : Side E → (Side E → ℝ) → ℝ} {a : Side E → ℝ}
    (h : ∀ j, HasPartial (f j) (a j) T i) :
    HasPartial (fun R => ∑ j, f j R) (∑ j, a j) T i :=
  HasDerivAt.fun_sum (fun j _ => h j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
