module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging the logarithms of the three entropy tests gives a single
test. Its exponential is bounded by the arithmetic mean of the three
original exponentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram Leaf MeasureTheory

theorem exp_mean_le (a b c : ℝ) :
    3 * Real.exp ((a + b + c) / 3) ≤ Real.exp a + Real.exp b + Real.exp c := by
  let m := (a+b+c)/3
  have ht (z : ℝ) : (z-m+1) * Real.exp m ≤ Real.exp z := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z-m)) (Real.exp_pos m).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  have he : (a-m+1) * Real.exp m + (b-m+1) * Real.exp m +
      (c-m+1) * Real.exp m = 3 * Real.exp m := by
    unfold m
    ring
  exact he.symm.trans_le (add_le_add (add_le_add (ht a) (ht b)) (ht c))

variable {V E : Type} [Fintype V] [Fintype E]
  {α T l : Side E → ℝ} {s y : ℝ}

omit [Fintype V] in
theorem base_pos (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ)
    (x : Vertex V E → Circle) : 0 < base u v α s T x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

omit [Fintype V] in
theorem continuous_base (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    Continuous (base u v α s T) :=
  continuous_const.mul (XY.continuous_angleWeight _ _ _)

theorem centered_bound (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hT : Pos T)
    (hy : 0 < y) (hy' : y < 1/4) (b : Bool) (hl : ∀ i, |l i| ≤ 1) :
    let q := charge u v
    let A := strength α s T
    ∫ x, base u v α s T x * Real.exp (y * score q A (select b l) x - gap q A y)
      ∂XY.product (Vertex V E) ≤ density u v α 0 s T := by
  intro q A
  have hh := angle_test q (strength_nonneg ha hs hT.nonneg) (select_le b hl) hy hy'
  rw [XY.angleAverage, div_le_one (XY.partition_pos _ _ _)] at hh
  rw [density_eq]
  unfold base
  simp only [mul_assoc, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) hh
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

variable [DecidableEq V] [DecidableEq E]

theorem continuous_probe (u v : E → V) (α : Side E → ℝ) (s y : ℝ) (b : Bool)
    (l T : Side E → ℝ) : Continuous (probe u v α s y b l T) := by
  unfold probe
  simp only [signal_sum]
  exact ((continuous_const.mul (continuous_score _ _ _)).sub continuous_const).div_const _

theorem angle_probe (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hT : Pos T)
    (hy : 0 < y) (hy' : y < 1/4) (b : Bool) (hl : ∀ i, |l i| ≤ 1) :
    3 * (∫ x, base u v α s T x * Real.exp (probe u v α s y b l T x)
      ∂XY.product (Vertex V E)) ≤
      density u v α 0 s T + moved u v α s (2*y) T + moved u v α s (-2*y) T := by
  let P := base u v α s T
  let Q := probe u v α s y b l T
  let r := ratio u v α s (2*y) T
  let t := ratio u v α s (-2*y) T
  let X := score (charge u v) (strength α s T) (select b l)
  let g := gap (charge u v) (strength α s T) y
  let a (x) := y * X x - g
  have e (x) : Q x = (a x + r + t) / 3 := by
    unfold Q probe a
    rw [signal_sum, add_assoc, show r + t = _ from ratio_pair u v α hs hT y]
    unfold X g
    ring
  let μ := XY.product (Vertex V E)
  have hi {F : (Vertex V E → Circle) → ℝ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP : Continuous P := continuous_base _ _ _ _ _
  have ha' : Continuous a := (continuous_const.mul (continuous_score _ _ _)).sub continuous_const
  have hA : Integrable (fun x => P x * Real.exp (a x)) μ := hi (hP.mul ha'.rexp)
  have hR := (hi hP).mul_const (Real.exp r)
  have ht := (hi hP).mul_const (Real.exp t)
  have hQ : Integrable (fun x => P x * Real.exp (Q x)) μ :=
    hi (hP.mul (continuous_probe u v α s y b l T).rexp)
  have h := integral_mono (hQ.const_mul (3:ℝ)) ((hA.fun_add hR).fun_add ht) (fun x => by
    dsimp only
    rw [e, mul_left_comm, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_mean_le _ _ _) (base_pos _ _ _ _ _ x).le)
  rw [integral_const_mul, integral_add (hA.fun_add hR) ht, integral_add hA hR,
    integral_mul_const, integral_mul_const] at h
  have h₀ : ∫ x, P x ∂μ = density u v α 0 s T := integral_base _ _ _ _ _
  rw [h₀, show density u v α 0 s T * Real.exp r = _ from exp_ratio u v α s (2*y) T,
    show density u v α 0 s T * Real.exp t = _ from exp_ratio u v α s (-2*y) T] at h
  exact h.trans (add_le_add (add_le_add (centered_bound u v ha hs hT hy hy' b hl)
    le_rfl) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
