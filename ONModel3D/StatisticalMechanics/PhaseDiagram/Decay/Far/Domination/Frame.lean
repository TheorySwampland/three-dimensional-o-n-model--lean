module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Reading
import Mathlib.Tactic

/-! The conditional covariance of two far windows is at most the weight of the paths which
avoid the observed set, along every axis, and the difference is a quadratic form of the
axis, arrival/project.md, between (2) and (3). A traceless reading in a plane is seen
from enough axes of this plane which it does not see. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean covariance)
open Markov (spins rest off vectors)
open scoped InnerProductSpace

/-- Four axes of a plane see a traceless reading of the plane. The numbers are the values
of the form on two axes, their sum and their difference. -/
theorem frame {x y s t A B P M : ℝ} (h : s + t = x + y) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hM : 0 ≤ M) (h1 : B ≤ 2 * A + 2 * P) (h2 : B ≤ 2 * A + 2 * M) (h3 : A ≤ 2 * B + 2 * P)
    (h4 : A ≤ 2 * B + 2 * M) : small (x - y) * (A + B) ≤
      12 * (small y * A + small x * B + small t * P + small s * M) := by
  have x0 := small_nonneg x
  have y0 := small_nonneg y
  have s0 := small_nonneg s
  have t0 := small_nonneg t
  have d0 := small_nonneg (x - y)
  have key {z : ℝ} (hz : |x - y| ≤ 4 * |z|) : small (x - y) ≤ 4 * small z :=
    small_scale (by norm_num) hz
  have hst (hs : |x - y| ≤ 2 * |x + y|) : |x - y| ≤ 4 * |s| ∨ |x - y| ≤ 4 * |t| := by
    by_contra! hc
    have := abs_add_le s t
    rw [h] at this
    linarith [hc.1, hc.2]
  have pA := mul_nonneg y0 hA
  have pB := mul_nonneg x0 hB
  have pP := mul_nonneg t0 hP
  have pM := mul_nonneg s0 hM
  by_cases hx : |x - y| ≤ 4 * |x|
  · by_cases hy : |x - y| ≤ 4 * |y|
    · nlinarith [mul_le_mul_of_nonneg_right (key hx) hB, mul_le_mul_of_nonneg_right (key hy) hA]
    · have h5 : |x - y| ≤ 2 * |x + y| := by
        have e1 := abs_sub_abs_le_abs_sub x (-y)
        have e2 := abs_sub x y
        rw [abs_neg, sub_neg_eq_add] at e1
        linarith [not_le.mp hy]
      have g1 := mul_le_mul_of_nonneg_right (key hx) hB
      rcases hst h5 with hs | ht
      · have g2 := mul_le_mul_of_nonneg_right (key hs) hM
        nlinarith [mul_le_mul_of_nonneg_left h4 d0]
      · have g2 := mul_le_mul_of_nonneg_right (key ht) hP
        nlinarith [mul_le_mul_of_nonneg_left h3 d0]
  · have h5 : |x - y| ≤ 2 * |x + y| ∧ |x - y| ≤ 4 * |y| := by
      have e1 := abs_sub_abs_le_abs_sub y (-x)
      have e2 := abs_sub x y
      rw [abs_neg, sub_neg_eq_add, add_comm y] at e1
      constructor <;> linarith [not_le.mp hx, abs_nonneg x, abs_nonneg y]
    have g1 := mul_le_mul_of_nonneg_right (key h5.2) hA
    rcases hst h5.1 with hs | ht
    · have g2 := mul_le_mul_of_nonneg_right (key hs) hM
      nlinarith [mul_le_mul_of_nonneg_left h2 d0]
    · have g2 := mul_le_mul_of_nonneg_right (key ht) hP
      nlinarith [mul_le_mul_of_nonneg_left h1 d0]

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {S : Finset V}
  {a b : V → ℝ}

/-- One component of a window of spins. -/
def load (a : V → ℝ) (e : SpinSpace N) (σ : V → Spin N) : ℝ := ∑ x, a x * coord e x σ

omit [DecidableEq V] in
theorem continuous_load (a : V → ℝ) (e : SpinSpace N) : Continuous (load a e) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_coord e x)

omit [DecidableEq V] in
theorem load_line (a : V → ℝ) (u v : SpinSpace N) (s : ℝ) (σ : V → Spin N) :
    load a (u + s • v) σ = load a u σ + s * load a v σ := by
  simp only [load, coord, inner_add_left, real_inner_smul_left, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The weight of the paths between two windows in the field of the observed spins. -/
def weight (J : V → V → ℝ) (S : Finset V) (a b : V → ℝ) (σ : V → Spin N) : ℝ :=
  ∑ x, ∑ y, a x * b y * kernel J S x y σ

theorem continuous_weight (hJ0 : ∀ x y, 0 ≤ J x y) (S : Finset V) (a b : V → ℝ) :
    Continuous (weight (N := N) J S a b) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_kernel hJ0 S x y)

/-- The prediction of one component of a window. -/
def guess (J : V → V → ℝ) (S : Finset V) (a : V → ℝ) (e : SpinSpace N) : (V → Spin N) → ℝ :=
  given J 0 S (load a e)

theorem continuous_guess (S : Finset V) (a : V → ℝ) (e : SpinSpace N) :
    Continuous (guess J S a e) := continuous_given S (continuous_load a e)

theorem given_add {F G : (V → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (ξ : V → Spin N) : given J 0 S (fun σ => F σ + G σ) ξ = given J 0 S F ξ + given J 0 S G ξ := by
  have h := given_sum (J := J) (h := 0) (S := S) Finset.univ (F := ![F, G])
    (fun k => by fin_cases k <;> [exact hF; exact hG]) ξ
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

theorem guess_line (a : V → ℝ) (u v : SpinSpace N) (s : ℝ) (ξ : V → Spin N) :
    guess J S a (u + s • v) ξ = guess J S a u ξ + s * guess J S a v ξ := by
  rw [guess, funext (load_line a u v s),
    given_add (continuous_load a u) (continuous_const.fun_mul (continuous_load a v)), given_const_mul]
  rfl

omit [DecidableEq V] in
theorem load_smul (a : V → ℝ) (v : SpinSpace N) (s : ℝ) (σ : V → Spin N) :
    load a (s • v) σ = s * load a v σ := by
  simp only [load, coord, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem guess_smul (a : V → ℝ) (v : SpinSpace N) (s : ℝ) (ξ : V → Spin N) :
    guess J S a (s • v) ξ = s * guess J S a v ξ := by
  rw [guess, funext (load_smul a v s), given_const_mul]
  rfl

/-- The excess of the paths over the conditional covariance along one axis. -/
def excess (J : V → V → ℝ) (S : Finset V) (a b : V → ℝ) (e : SpinSpace N) (ξ : V → Spin N) : ℝ :=
  ‖e‖ ^ 2 * weight J S a b ξ - given J 0 S (fun σ => load a e σ * load b e σ) ξ +
    guess J S a e ξ * guess J S b e ξ

theorem excess_smul (a b : V → ℝ) (v : SpinSpace N) (s : ℝ) (ξ : V → Spin N) :
    excess J S a b (s • v) ξ = s ^ 2 * excess J S a b v ξ := by
  have h1 : given J 0 S (fun σ => load a (s • v) σ * load b (s • v) σ) ξ =
      s ^ 2 * given J 0 S (fun σ => load a v σ * load b v σ) ξ := by
    rw [← given_const_mul]
    exact congrArg (fun F => given J 0 S F ξ) (funext fun σ => by
      rw [load_smul, load_smul]; ring)
  rw [excess, h1, guess_smul, guess_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, excess]
  ring

theorem excess_line (a b : V → ℝ) (u v : SpinSpace N) (ξ : V → Spin N) :
    ∃ r, ∀ s : ℝ, excess J S a b (u + s • v) ξ =
      excess J S a b u ξ + s * r + s ^ 2 * excess J S a b v ξ := by
  have cl (a : V → ℝ) (e : SpinSpace N) := continuous_load a e
  refine ⟨2 * ⟪u, v⟫_ℝ * weight J S a b ξ - (given J 0 S (fun σ => load a u σ * load b v σ) ξ +
    given J 0 S (fun σ => load a v σ * load b u σ) ξ) +
      (guess J S a u ξ * guess J S b v ξ + guess J S a v ξ * guess J S b u ξ), fun s => ?_⟩
  have h1 : given J 0 S (fun σ => load a (u + s • v) σ * load b (u + s • v) σ) ξ =
      given J 0 S (fun σ => load a u σ * load b u σ) ξ +
        (s * (given J 0 S (fun σ => load a u σ * load b v σ) ξ +
          given J 0 S (fun σ => load a v σ * load b u σ) ξ) +
            s ^ 2 * given J 0 S (fun σ => load a v σ * load b v σ) ξ) := by
    rw [← given_add ((cl a u).fun_mul (cl b v)) ((cl a v).fun_mul (cl b u)), ← given_const_mul,
      ← given_const_mul, ← given_add (continuous_const.fun_mul (((cl a u).fun_mul (cl b v)).fun_add
        ((cl a v).fun_mul (cl b u)))) (continuous_const.fun_mul ((cl a v).fun_mul (cl b v))),
      ← given_add ((cl a u).fun_mul (cl b u)) ((continuous_const.fun_mul (((cl a u).fun_mul
        (cl b v)).fun_add ((cl a v).fun_mul (cl b u)))).fun_add
          (continuous_const.fun_mul ((cl a v).fun_mul (cl b v))))]
    exact congrArg (fun F => given J 0 S F ξ) (funext fun σ => by
      rw [load_line, load_line]; ring)
  have h2 : ‖u + s • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * s * ⟪u, v⟫_ℝ + s ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [excess, h1, h2, guess_line, guess_line, excess, excess]
  ring

/-- The conditional covariance is at most the weight of the paths along every axis. -/
theorem excess_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : ∀ x ∈ S, a x = 0) (hbS : ∀ x ∈ S, b x = 0) (e : SpinSpace N) (ξ : V → Spin N) :
    0 ≤ excess J S a b e ξ := by
  let H := spins (off J (S : Set V)) (rest J 0 S (vectors ξ))
  have cH : Continuous H := Markov.continuous_spins _ _
  have hl {a : V → ℝ} (haS : ∀ x ∈ S, a x = 0) (η : V → Spin N) :
      load a e (splice S η ξ) = load a e η := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [haS x hx]
    · simp [coord, splice, hx]
  have h1 : given J 0 S (fun σ => load a e σ * load b e σ) ξ - guess J S a e ξ * guess J S b e ξ =
      ∑ x, ∑ y, a x * b y * covariance H (coord e x) (coord e y) := by
    rw [guess, guess, given_eq_mean hJ, given_eq_mean hJ, given_eq_mean hJ]
    simp only [hl haS, hl hbS]
    have e1 (a : V → ℝ) : mean H (load a e) = ∑ x, a x * mean H (coord e x) := by
      have := mean_sum (J := off J (S : Set V)) (h := rest J 0 S (vectors ξ)) Finset.univ
        (F := fun x σ => a x * coord e x σ) fun x => continuous_const.mul (continuous_coord e x)
      simp only [mean_const_mul] at this
      exact this
    have e2 : mean H (fun σ => load a e σ * load b e σ) =
        ∑ x, ∑ y, a x * b y * mean H (fun σ => coord e x σ * coord e y σ) := by
      have h2 (σ : V → Spin N) : load a e σ * load b e σ =
          ∑ x, ∑ y, a x * b y * (coord e x σ * coord e y σ) := by
        rw [load, load, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have cc (x y : V) : Continuous fun σ : V → Spin N => a x * b y * (coord e x σ * coord e y σ) :=
        continuous_const.mul ((continuous_coord e x).mul (continuous_coord e y))
      simp only [h2]
      rw [mean_sum (J := off J (S : Set V)) (h := rest J 0 S (vectors ξ)) Finset.univ
        (F := fun x σ => ∑ y, a x * b y * (coord e x σ * coord e y σ))
        fun x => continuous_finsetSum _ fun y _ => cc x y]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mean_sum (J := off J (S : Set V)) (h := rest J 0 S (vectors ξ)) Finset.univ
        (F := fun y σ => a x * b y * (coord e x σ * coord e y σ)) fun y => cc x y]
      exact Finset.sum_congr rfl fun y _ => mean_const_mul _ _ _
    rw [e2, e1, e1, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [covariance]; ring
  have h2 : excess J S a b e ξ = ‖e‖ ^ 2 * weight J S a b ξ -
      ∑ x, ∑ y, a x * b y * covariance H (coord e x) (coord e y) := by
    rw [← h1, excess]; ring
  rw [h2, sub_nonneg, weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h3 := (le_abs_self _).trans (covariance_le (h := rest J 0 S (vectors ξ))
    (J := off J (S : Set V)) (fun x y => by simp only [off, hJ x y, or_comm])
      (Markov.off_nonneg hJ0 _) x y e e)
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (ha x) (hb y))).trans_eq ?_
  rw [kernel]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
