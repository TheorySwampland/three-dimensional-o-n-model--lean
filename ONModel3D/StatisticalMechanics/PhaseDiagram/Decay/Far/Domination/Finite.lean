module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Frame
import Mathlib.Tactic

/-! The pairing of two far legs with a bounded observable of the observed spins on a finite
graph, arrival/project.md (3) and (4) with the frames. The observable is small where a
traceless reading in the plane of the legs is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins vectors)
open Cut (IsBlind)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {S : Finset V}
  {a b : V → ℝ} {c : V → V → ℝ} {e p q r : SpinSpace N}

/-- The difference of a quadratic reading of the observed spins on two axes. -/
def diff (S : Finset V) (c : V → V → ℝ) (p q : SpinSpace N) (y : V → SpinSpace N) : ℝ :=
  ∑ x ∈ S, ∑ z ∈ S, c x z * (⟪p, y x⟫_ℝ * ⟪p, y z⟫_ℝ - ⟪q, y x⟫_ℝ * ⟪q, y z⟫_ℝ)

omit [DecidableEq V] in
theorem contDiff_diff : ContDiff ℝ 1 (diff S c p q) := by
  have h (p : SpinSpace N) (x : V) : ContDiff ℝ 1 fun y : V → SpinSpace N => ⟪p, y x⟫_ℝ :=
    contDiff_const.inner ℝ (contDiff_apply ℝ (fun _ : V => SpinSpace N) x)
  exact ContDiff.sum fun x _ => ContDiff.sum fun z _ =>
    contDiff_const.mul (((h p x).mul (h p z)).sub ((h q x).mul (h q z)))

omit [Fintype V] [DecidableEq V] in
theorem diff_dependsOn : DependsOn (diff S c p q) (S : Set V) := fun y y' h =>
  Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun z hz => by
    rw [h x (Finset.mem_coe.mpr hx), h z (Finset.mem_coe.mpr hz)]

omit [Fintype V] in
theorem diff_blind (hp : ⟪p, e⟫_ℝ = 0) (hq : ⟪q, e⟫_ℝ = 0) : IsBlind e (diff S c p q) := by
  intro y x t
  have h {p : SpinSpace N} (hp : ⟪p, e⟫_ℝ = 0) (z : V) :
      ⟪p, update y x (y x + t • e) z⟫_ℝ = ⟪p, y z⟫_ℝ := by
    by_cases hz : z = x
    · subst hz
      rw [update_self, inner_add_right, real_inner_smul_right, hp, mul_zero, add_zero]
    · rw [update_of_ne hz]
  simp only [diff, h hp, h hq]

/-- The reading of the observed spins on two axes. -/
def view (S : Finset V) (c : V → V → ℝ) (p q : SpinSpace N) (σ : V → Spin N) : ℝ :=
  small (diff S c p q (vectors σ))

omit [DecidableEq V] in
theorem continuous_view : Continuous (view S c p q) :=
  continuous_small.comp (contDiff_diff.continuous.comp Markov.continuous_vectors)

omit [Fintype V] [DecidableEq V] in
theorem view_dependsOn : DependsOn (view S c p q) (S : Set V) := fun σ τ h =>
  congrArg small (diff_dependsOn fun x hx => by rw [vectors, vectors, h x hx])

/-- The excess against a reading which does not see its axis is at most the predictions. -/
theorem mean_excess_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : ∀ x ∈ S, a x = 0) (he : ‖e‖ = 1) (hp : ⟪p, e⟫_ℝ = 0) (hq : ⟪q, e⟫_ℝ = 0) :
    mean (spins J 0) (fun σ => view S c p q σ * excess J S a b e σ) ≤
      mean (spins J 0) fun σ => view S c p q σ * (guess J S a e σ * guess J S b e σ) := by
  have cH := Markov.continuous_spins (N := N) J 0
  have cv : Continuous (view S c p q) := continuous_view
  have cw := continuous_weight (N := N) hJ0 S a b
  have cl : Continuous fun σ : V → Spin N => load a e σ * load b e σ :=
    (continuous_load a e).fun_mul (continuous_load b e)
  have cg := continuous_given (J := J) (h := 0) S cl
  have cm := (continuous_guess (J := J) S a e).fun_mul (continuous_guess (J := J) S b e)
  have h1 : mean (spins J 0) (fun σ => view S c p q σ * weight J S a b σ) ≤
      mean (spins J 0) fun σ => view S c p q σ * (load a e σ * load b e σ) := by
    have e1 (σ : V → Spin N) : view S c p q σ * weight J S a b σ =
        ∑ x, ∑ y, a x * b y * (view S c p q σ * kernel J S x y σ) := by
      rw [weight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 (σ : V → Spin N) : view S c p q σ * (load a e σ * load b e σ) =
        ∑ x, ∑ y, a x * b y * (view S c p q σ * (coord e x σ * coord e y σ)) := by
      rw [load, load, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have c1 (x y : V) := cv.fun_mul (continuous_kernel (N := N) hJ0 S x y)
    have c2 (x y : V) := cv.fun_mul ((continuous_coord e x).fun_mul (continuous_coord e y))
    have hs {F : V → V → (V → Spin N) → ℝ} (hF : ∀ x y, Continuous (F x y)) :
        mean (spins J 0) (fun σ => ∑ x, ∑ y, a x * b y * F x y σ) =
          ∑ x, ∑ y, a x * b y * mean (spins J 0) (F x y) := by
      rw [mean_sum Finset.univ (F := fun x σ => ∑ y, a x * b y * F x y σ)
        fun x => continuous_finsetSum _ fun y _ => continuous_const.mul (hF x y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mean_sum Finset.univ (F := fun y σ => a x * b y * F x y σ)
        fun y => continuous_const.mul (hF x y)]
      exact Finset.sum_congr rfl fun y _ => mean_const_mul _ _ _
    simp only [e1, e2]
    rw [hs c1, hs c2]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hx : x ∈ S
    · simp [haS x hx]
    · exact mul_le_mul_of_nonneg_left (mean_small_le hJ hJ0 he contDiff_diff diff_dependsOn
        (diff_blind hp hq) hx y) (mul_nonneg (ha x) (hb y))
  have h2 : mean (spins J 0) (fun σ => view S c p q σ * given J 0 S (fun σ => load a e σ * load b e σ) σ) =
      mean (spins J 0) fun σ => view S c p q σ * (load a e σ * load b e σ) :=
    mean_mul_given cv view_dependsOn cl
  have h3 : mean (spins J 0) (fun σ => view S c p q σ * excess J S a b e σ) =
      mean (spins J 0) (fun σ => view S c p q σ * weight J S a b σ) -
        mean (spins J 0) (fun σ => view S c p q σ * given J 0 S (fun σ => load a e σ * load b e σ) σ) +
          mean (spins J 0) fun σ => view S c p q σ * (guess J S a e σ * guess J S b e σ) := by
    rw [← mean_sub _ (cv.fun_mul cw) (cv.fun_mul cg) cH,
      ← mean_add _ ((cv.fun_mul cw).fun_sub (cv.fun_mul cg)) (cv.fun_mul cm) cH]
    refine congrArg _ (funext fun σ => ?_)
    rw [excess, he]
    ring
  linarith

theorem continuous_excess (hJ0 : ∀ x y, 0 ≤ J x y) (a b : V → ℝ) (e : SpinSpace N) :
    Continuous (excess J S a b e) :=
  ((continuous_const.fun_mul (continuous_weight hJ0 S a b)).fun_sub
    (continuous_given S ((continuous_load a e).fun_mul (continuous_load b e)))).fun_add
      ((continuous_guess S a e).fun_mul (continuous_guess S b e))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
