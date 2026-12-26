module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Energy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Swap
import Mathlib.Tactic

/-! After paired replacement, the only unbounded factors not included
in the target density are normalized discarded likelihoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}
variable [Fintype V] [Fintype E]

theorem compare (hd : Degree G) (hK : 1 ≤ K) (I : Finset E)
    (x y : Base N V E) (hx : Keep K I x) {w : ℝ} (hw : 0 ≤ w)
    (hu : w ≤ Real.exp (8 * I.card)) :
    density G x * (weight G.β K I y.2 * w) ≤ Real.exp (cost G.β * (1 + K) * I.card) *
      density G (replace G I x y) * spare G I (replace G I y x) := by
  let a := density G (replace G I x y)
  let b := spare G I (replace G I y x)
  have ha : 0 < a := density_pos _ _
  have hb : 0 < b := spare_pos _ _ _
  change _ ≤ Real.exp _ * a * b
  by_cases hy : weight G.β K I y.2 = 0
  · rw [hy, zero_mul, mul_zero]
    positivity
  have h1 := density_le G I hK x y hx hy
  have h2 := mul_le_mul (weight_le G.pos hK I y.2) hu hw (Real.exp_pos _).le
  refine (mul_le_mul h1 h2 (mul_nonneg (weight_nonneg _ _ _ _) hw)
    ((density_pos G x).le.trans h1)).trans ?_
  have h3 := Real.exp_le_exp.mpr (budget_le hd I hK)
  rw [Real.exp_add, Real.exp_add] at h3
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 ha.le) hb.le)
  unfold a b
  exact le_of_eq (by ring)

theorem compare_base (hd : Degree G) (hK : 1 ≤ K) (I : Finset E) (x y : Base N V E)
    (hx : Keep K I x) :
    density G x * weight G.β K I y.2 ≤ Real.exp (cost G.β * (1 + K) * I.card) *
      density G (replace G I x y) * spare G I (replace G I y x) := by
  simpa only [mul_one] using compare hd hK I x y hx zero_le_one (Real.one_le_exp (by positivity))

theorem compare_world (hd : Degree G) (hK : 1 ≤ K) (hκ : 1/2 ≤ Clip.κ m Δ R) (I : Finset E)
    (x y : World N V E m) (hx : Keep K I x.1) :
    density G x.1 * worldWeight G Δ K R I y ≤ Real.exp (cost G.β * (1 + K) * I.card) *
      density G (replaceWorld G I x y).1 * spare G I (replaceWorld G I y x).1 :=
  compare hd hK I x.1 y.1 hx (Clip.normalized_nonneg _ _ _ _) (normalized_le I hκ y.2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
