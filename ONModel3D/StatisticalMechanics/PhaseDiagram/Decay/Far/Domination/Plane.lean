module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Finite
import Mathlib.Tactic

/-! Two far legs in a plane against a bounded observable of the observed spins, on a finite
graph. The bound is by the squares of the predictions of both legs, arrival/project.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {S : Finset V}
  {a b : V → ℝ} {c : V → V → ℝ} {p q r : SpinSpace N}

/-- The half of the diagonal of two axes. -/
def half (p q : SpinSpace N) : SpinSpace N := (√2)⁻¹ • (p + q)

theorem two_inv_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

/-- Three orthogonal unit axes. -/
structure IsFrame (p q r : SpinSpace N) : Prop where
  first : ‖p‖ = 1
  second : ‖q‖ = 1
  third : ‖r‖ = 1
  plane : ⟪p, q⟫_ℝ = 0
  left : ⟪p, r⟫_ℝ = 0
  right : ⟪q, r⟫_ℝ = 0

theorem norm_half (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : ⟪p, q⟫_ℝ = 0) : ‖half p q‖ = 1 := by
  have h1 : ‖half p q‖ ^ 2 = 1 := by
    rw [half, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, two_inv_sq, norm_add_sq_real, h, hp, hq]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h1, one_pow])

theorem inner_half (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ⟪half p q, half p (-q)⟫_ℝ = 0 := by
  rw [half, half, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hp, hq, real_inner_comm p q]
  ring

theorem half_inner (hp : ⟪p, r⟫_ℝ = 0) (hq : ⟪q, r⟫_ℝ = 0) : ⟪half p q, r⟫_ℝ = 0 := by
  rw [half, real_inner_smul_left, inner_add_left, hp, hq, add_zero, mul_zero]

omit [Fintype V] [DecidableEq V] in
theorem diff_half (S : Finset V) (c : V → V → ℝ) (p q r : SpinSpace N) (y : V → SpinSpace N) :
    diff S c (half p q) r y + diff S c (half p (-q)) r y = diff S c p r y + diff S c q r y := by
  have h2 := two_inv_sq
  simp only [diff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [half, real_inner_smul_left, inner_add_left, inner_neg_left]
  linear_combination (2 * c x z * (⟪p, y x⟫_ℝ * ⟪p, y z⟫_ℝ + ⟪q, y x⟫_ℝ * ⟪q, y z⟫_ℝ)) * h2

omit [Fintype V] [DecidableEq V] in
theorem diff_sub (S : Finset V) (c : V → V → ℝ) (p q r : SpinSpace N) (y : V → SpinSpace N) :
    diff S c p r y - diff S c q r y = diff S c p q y := by
  simp only [diff, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

/-- All readings of the frames. -/
def sight (S : Finset V) (c : V → V → ℝ) (p q r : SpinSpace N) (σ : V → Spin N) : ℝ :=
  view S c p q σ + view S c p r σ + view S c q r σ + view S c (half p q) r σ +
    view S c (half p (-q)) r σ

/-- The squares of the predictions of two windows in a plane. -/
def reach (J : V → V → ℝ) (S : Finset V) (a b : V → ℝ) (p q : SpinSpace N) (σ : V → Spin N) : ℝ :=
  guess J S a p σ ^ 2 + guess J S a q σ ^ 2 + guess J S b p σ ^ 2 + guess J S b q σ ^ 2

theorem continuous_reach : Continuous (reach J S a b p q) := by
  have h (a : V → ℝ) (e : SpinSpace N) := (continuous_guess (J := J) S a e).fun_pow 2
  exact (((h a p).fun_add (h a q)).fun_add (h b p)).fun_add (h b q)

theorem guess_half (a : V → ℝ) (p q : SpinSpace N) (σ : V → Spin N) :
    guess J S a (half p q) σ = (√2)⁻¹ * (guess J S a p σ + guess J S a q σ) := by
  have h := guess_line (J := J) (S := S) a p q 1 σ
  rw [one_smul, one_mul] at h
  rw [half, guess_smul, h]

theorem guess_neg (a : V → ℝ) (q : SpinSpace N) (σ : V → Spin N) :
    guess J S a (-q) σ = -guess J S a q σ := by
  rw [← neg_one_smul ℝ q, guess_smul, neg_one_mul]

theorem guess_mul_half_le (a b : V → ℝ) (p q : SpinSpace N) (σ : V → Spin N) :
    guess J S a (half p q) σ * guess J S b (half p q) σ ≤ reach J S a b p q σ / 2 := by
  rw [guess_half, guess_half, reach]
  have e : (√2)⁻¹ * (guess J S a p σ + guess J S a q σ) * ((√2)⁻¹ * (guess J S b p σ + guess J S b q σ)) =
      (guess J S a p σ + guess J S a q σ) * (guess J S b p σ + guess J S b q σ) / 2 := by
    linear_combination ((guess J S a p σ + guess J S a q σ) *
      (guess J S b p σ + guess J S b q σ)) * two_inv_sq
  rw [e]
  nlinarith [sq_nonneg (guess J S a p σ + guess J S a q σ - guess J S b p σ - guess J S b q σ),
    sq_nonneg (guess J S a p σ - guess J S a q σ), sq_nonneg (guess J S b p σ - guess J S b q σ)]

/-- The excess on the axes of the plane against the first reading. -/
theorem view_excess_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : ∀ x ∈ S, a x = 0) (hbS : ∀ x ∈ S, b x = 0) (c : V → V → ℝ) (p q r : SpinSpace N)
    (σ : V → Spin N) : view S c p q σ * (excess J S a b p σ + excess J S a b q σ) ≤
      12 * (view S c q r σ * excess J S a b p σ + view S c p r σ * excess J S a b q σ) +
        24 * (view S c (half p (-q)) r σ * excess J S a b (half p q) σ +
          view S c (half p q) r σ * excess J S a b (half p (-q)) σ) := by
  have hE (e : SpinSpace N) := excess_nonneg hJ hJ0 ha hb haS hbS e σ
  obtain ⟨R, hR⟩ := excess_line (J := J) (S := S) a b p q σ
  have h2 (q : SpinSpace N) : excess J S a b (half p q) σ = excess J S a b (p + q) σ / 2 := by
    rw [half, excess_smul, two_inv_sq]; ring
  have h3 := hR 1
  have h4 := hR (-1)
  rw [one_smul] at h3
  rw [neg_one_smul] at h4
  have g1 := (hE _).trans_eq (hR (1 / 2))
  have g2 := (hE _).trans_eq (hR 2)
  have g3 := (hE _).trans_eq (hR (-1 / 2))
  have g4 := (hE _).trans_eq (hR (-2))
  have key := frame (x := diff S c p r (vectors σ)) (y := diff S c q r (vectors σ))
    (s := diff S c (half p q) r (vectors σ)) (t := diff S c (half p (-q)) r (vectors σ))
    (A := excess J S a b p σ) (B := excess J S a b q σ) (P := excess J S a b (p + q) σ)
    (M := excess J S a b (p + -q) σ) (diff_half S c p q r _) (hE p) (hE q) (hE _) (hE _)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [diff_sub] at key
  refine key.trans_eq ?_
  rw [h2, h2]
  simp only [view]
  ring

/-- Two far legs against a bounded observable of the observed spins. -/
theorem abs_mean_far_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : ∀ x ∈ S, a x = 0) (hbS : ∀ x ∈ S, b x = 0) (hf : IsFrame p q r)
    {g : (V → Spin N) → ℝ} (hg : Continuous g) (hgS : DependsOn g (S : Set V))
    (hle : ∀ σ, |g σ| ≤ 2 * view S c p q σ) :
    |mean (spins J 0) (fun σ => g σ * (load a p σ * load b p σ - load a q σ * load b q σ))| ≤
      24 * mean (spins J 0) fun σ => sight S c p q r σ * reach J S a b p q σ := by
  have cH := Markov.continuous_spins (N := N) J 0
  have cl (e : SpinSpace N) : Continuous fun σ : V → Spin N => load a e σ * load b e σ :=
    (continuous_load a e).fun_mul (continuous_load b e)
  have cv (p q : SpinSpace N) : Continuous (view S c p q) := continuous_view
  have cE (e : SpinSpace N) := continuous_excess (S := S) hJ0 a b e
  have cm (e : SpinSpace N) := (continuous_guess (J := J) S a e).fun_mul (continuous_guess (J := J) S b e)
  have cR : Continuous (reach J S a b p q) := continuous_reach
  have hE (e : SpinSpace N) (σ) := excess_nonneg hJ hJ0 ha hb haS hbS e σ
  have hR0 (σ : V → Spin N) : 0 ≤ reach J S a b p q σ := by unfold reach; positivity
  -- the conditional means of the legs
  have h1 : mean (spins J 0) (fun σ => g σ * (load a p σ * load b p σ - load a q σ * load b q σ)) =
      mean (spins J 0) fun σ => g σ * ((guess J S a p σ * guess J S b p σ - excess J S a b p σ) -
        (guess J S a q σ * guess J S b q σ - excess J S a b q σ)) := by
    rw [← mean_mul_given hg hgS ((cl p).fun_sub (cl q))]
    refine congrArg _ (funext fun σ => congrArg (g σ * ·) ?_)
    have h2 : given J 0 S (fun σ => load a p σ * load b p σ - load a q σ * load b q σ) σ =
        given J 0 S (fun σ => load a p σ * load b p σ) σ -
          given J 0 S (fun σ => load a q σ * load b q σ) σ := by
      have h3 := given_add (J := J) (S := S) ((cl p).fun_sub (cl q)) (cl q) σ
      simp only [sub_add_cancel] at h3
      linarith
    rw [h2, excess, excess, hf.first, hf.second]
    ring
  have key (e s : SpinSpace N) (he : ‖e‖ = 1) (hs : ⟪s, e⟫_ℝ = 0) (hr : ⟪r, e⟫_ℝ = 0)
      (hm : ∀ σ, guess J S a e σ * guess J S b e σ ≤ reach J S a b p q σ / 2) :
      mean (spins J 0) (fun σ => view S c s r σ * excess J S a b e σ) ≤
        mean (spins J 0) fun σ => view S c s r σ * (reach J S a b p q σ / 2) :=
    (mean_excess_le hJ hJ0 ha hb haS he hs hr).trans (mean_mono cH ((cv s r).fun_mul (cm e))
      ((cv s r).fun_mul (cR.div_const 2)) fun σ =>
        mul_le_mul_of_nonneg_left (hm σ) (small_nonneg _))
  have n2 : ‖-q‖ = 1 := by rw [norm_neg, hf.second]
  have o1 : ⟪p, -q⟫_ℝ = 0 := by rw [inner_neg_right, hf.plane, neg_zero]
  have o2 : ⟪-q, r⟫_ℝ = 0 := by rw [inner_neg_left, hf.right, neg_zero]
  have hrev (σ) : reach J S a b p (-q) σ = reach J S a b p q σ := by
    simp only [reach, guess_neg, neg_sq]
  have k1 := key p q hf.first (by rw [real_inner_comm, hf.plane]) (by rw [real_inner_comm, hf.left])
    fun σ => by
      rw [reach]
      nlinarith [sq_nonneg (guess J S a p σ - guess J S b p σ),
        sq_nonneg (guess J S a q σ), sq_nonneg (guess J S b q σ)]
  have k2 := key q p hf.second hf.plane (by rw [real_inner_comm, hf.right])
    fun σ => by
      rw [reach]
      nlinarith [sq_nonneg (guess J S a q σ - guess J S b q σ),
        sq_nonneg (guess J S a p σ), sq_nonneg (guess J S b p σ)]
  have k3 := key (half p q) (half p (-q)) (norm_half hf.first hf.second hf.plane)
    (by rw [real_inner_comm, inner_half hf.first hf.second])
    (by rw [real_inner_comm, half_inner hf.left hf.right]) fun σ => guess_mul_half_le a b p q σ
  have k4 := key (half p (-q)) (half p q) (norm_half hf.first n2 o1)
    (inner_half hf.first hf.second)
    (by rw [real_inner_comm, half_inner hf.left o2])
    fun σ => (guess_mul_half_le a b p (-q) σ).trans_eq (by rw [hrev])
  let E (s e : SpinSpace N) (σ : V → Spin N) : ℝ := view S c s r σ * excess J S a b e σ
  have cEE (s e : SpinSpace N) : Continuous (E s e) := (cv s r).fun_mul (cE e)
  let T (s t : SpinSpace N) (σ : V → Spin N) : ℝ := view S c s t σ * reach J S a b p q σ
  have cT (s t : SpinSpace N) : Continuous (T s t) := (cv s t).fun_mul cR
  -- the pointwise bound
  let U (σ : V → Spin N) : ℝ := T p q σ + ((24 * E q p σ + 24 * E p q σ) +
    (48 * E (half p (-q)) (half p q) σ + 48 * E (half p q) (half p (-q)) σ))
  have cc {F : (V → Spin N) → ℝ} (t : ℝ) (hF : Continuous F) : Continuous fun σ => t * F σ :=
    continuous_const.fun_mul hF
  have c1 := (cc 24 (cEE q p)).fun_add (cc 24 (cEE p q))
  have c2 := (cc 48 (cEE (half p (-q)) (half p q))).fun_add (cc 48 (cEE (half p q) (half p (-q))))
  have cU : Continuous U := (cT p q).fun_add (c1.fun_add c2)
  have hpt (σ : V → Spin N) : |g σ * ((guess J S a p σ * guess J S b p σ - excess J S a b p σ) -
      (guess J S a q σ * guess J S b q σ - excess J S a b q σ))| ≤ U σ := by
    have g0 := small_nonneg (diff S c p q (vectors σ))
    have h3 := view_excess_le hJ hJ0 ha hb haS hbS c p q r σ
    have h4 : |(guess J S a p σ * guess J S b p σ - excess J S a b p σ) -
        (guess J S a q σ * guess J S b q σ - excess J S a b q σ)| ≤
          reach J S a b p q σ / 2 + (excess J S a b p σ + excess J S a b q σ) := by
      have e1 := hE p σ
      have e2 := hE q σ
      rw [abs_le, reach]
      constructor <;> nlinarith [sq_nonneg (guess J S a p σ - guess J S b p σ),
        sq_nonneg (guess J S a p σ + guess J S b p σ), sq_nonneg (guess J S a q σ - guess J S b q σ),
        sq_nonneg (guess J S a q σ + guess J S b q σ)]
    rw [abs_mul]
    refine (mul_le_mul (hle σ) h4 (abs_nonneg _) (mul_nonneg zero_le_two g0)).trans ?_
    simp only [U, E, T]
    linarith
  rw [h1]
  have cF := hg.fun_mul (((cm p).fun_sub (cE p)).fun_sub ((cm q).fun_sub (cE q)))
  have hab := abs_le'.mpr ⟨mean_mono cH cF cU fun σ => (le_abs_self _).trans (hpt σ),
    (mean_neg _ _).symm.trans_le (mean_mono cH cF.fun_neg cU fun σ => (neg_le_abs _).trans (hpt σ))⟩
  refine hab.trans ?_
  have hU : mean (spins J 0) U = mean (spins J 0) (T p q) +
      ((24 * mean (spins J 0) (E q p) + 24 * mean (spins J 0) (E p q)) +
        (48 * mean (spins J 0) (E (half p (-q)) (half p q)) +
          48 * mean (spins J 0) (E (half p q) (half p (-q))))) := by
    simp only [U]
    rw [mean_add _ (cT p q) (c1.fun_add c2) cH, mean_add _ c1 c2 cH,
      mean_add _ (cc 24 (cEE q p)) (cc 24 (cEE p q)) cH,
      mean_add _ (cc 48 (cEE (half p (-q)) (half p q))) (cc 48 (cEE (half p q) (half p (-q)))) cH]
    simp only [mean_const_mul]
  have hhalf (s : SpinSpace N) : mean (spins J 0) (fun σ => view S c s r σ * (reach J S a b p q σ / 2)) =
      mean (spins J 0) (T s r) / 2 := by
    rw [div_eq_inv_mul, ← mean_const_mul]
    exact congrArg _ (funext fun σ => by simp only [T]; ring)
  have hsum : mean (spins J 0) (fun σ => sight S c p q r σ * reach J S a b p q σ) =
      mean (spins J 0) (T p q) + mean (spins J 0) (T p r) + mean (spins J 0) (T q r) +
        mean (spins J 0) (T (half p q) r) + mean (spins J 0) (T (half p (-q)) r) := by
    rw [← mean_add _ (cT p q) (cT p r) cH, ← mean_add _ ((cT p q).fun_add (cT p r)) (cT q r) cH,
      ← mean_add _ (((cT p q).fun_add (cT p r)).fun_add (cT q r)) (cT (half p q) r) cH,
      ← mean_add _ ((((cT p q).fun_add (cT p r)).fun_add (cT q r)).fun_add (cT (half p q) r))
        (cT (half p (-q)) r) cH]
    exact congrArg _ (funext fun σ => by simp only [T, sight]; ring)
  have hT (s t : SpinSpace N) : 0 ≤ mean (spins J 0) (T s t) :=
    (mean_const cH 0).symm.trans_le (mean_mono cH continuous_const (cT s t) fun σ =>
      mul_nonneg (small_nonneg _) (hR0 σ))
  rw [hhalf] at k1 k2 k3 k4
  rw [hU, hsum]
  have t1 := hT p q
  have t2 := hT p r
  have t3 := hT q r
  simp only [E]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
