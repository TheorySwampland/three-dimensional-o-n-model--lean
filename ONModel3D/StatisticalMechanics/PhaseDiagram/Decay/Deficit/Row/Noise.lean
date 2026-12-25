module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Definition
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The quadratic variation of a martingale with binary noise is exponentially small
relative to a bound of the martingale itself, slow/far.md, the probability estimate. The
bound is only needed on the event considered, no conditioning is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Finset

variable {Ω I : Type}


/-- A sequence of centered values of size between one half and three halves. -/
structure Noise [Fintype Ω] (T : Schatten.Tree Ω) (K : ℕ) (ε : ℕ → Ω → ℝ) : Prop where
  known : ∀ k < K, T.Known (k+1) (ε k)
  center : ∀ k < K, ∀ X : Ω → ℝ, T.Known k X → T.mean (fun ω => X ω * ε k ω) = 0
  lower : ∀ k < K, ∀ ω, 1/4 ≤ ε k ω ^ 2
  upper : ∀ k < K, ∀ ω, ε k ω ^ 2 ≤ 9/4

/-- The probability of an event. -/
def prob [Fintype Ω] (T : Schatten.Tree Ω) (P : Ω → Prop) : ℝ := by
  classical exact ∑ ω with P ω, T.weight ω

theorem prob_eq [Fintype Ω] (T : Schatten.Tree Ω) (P : Ω → Prop) [DecidablePred P] :
    prob T P = ∑ ω with P ω, T.weight ω := by
  rw [prob]; congr!

theorem prob_nonneg [Fintype Ω] (T : Schatten.Tree Ω) (P : Ω → Prop) : 0 ≤ prob T P :=
  sum_nonneg fun ω _ => (T.pos ω).le

theorem prob_mono [Fintype Ω] (T : Schatten.Tree Ω) {P P' : Ω → Prop} (h : ∀ ω, P ω → P' ω) : prob T P ≤ prob T P' := by
  classical
  rw [prob_eq, prob_eq]
  exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ => h ω)
    fun ω _ _ => (T.pos ω).le

variable {K : ℕ} {ε : ℕ → Ω → ℝ} {n : ℕ → Ω → I → ℝ} {B : ℝ}

/-- The martingale with the coefficients `n`. -/
def walk (ε : ℕ → Ω → ℝ) (n : ℕ → Ω → I → ℝ) (k : ℕ) (ω : Ω) (i : I) : ℝ :=
  ∑ j ∈ range k, n j ω i * ε j ω

theorem walk_succ (k : ℕ) (ω : Ω) (i : I) :
    walk ε n (k+1) ω i = walk ε n k ω i + n k ω i * ε k ω := sum_range_succ _ _

variable [Fintype I]

/-- The energy of the coefficients. -/
def energy (n : ℕ → Ω → I → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range k, ∑ i, n j ω i ^ 2

variable [Fintype Ω] {T : Schatten.Tree Ω}

omit [Fintype I] in
theorem Known.mono {A : Type} {X : Ω → A} {k l : ℕ} (hkl : k ≤ l) (h : T.Known k X) :
    T.Known l X := fun ω ω' h' => h ω ω' (T.anti hkl h')

omit [Fintype I] in
theorem known_walk (hε : Noise T K ε) (hn : ∀ k < K, T.Known k (n k)) {k : ℕ} (hk : k ≤ K) :
    T.Known k (walk ε n k) := fun ω ω' h => by
  ext i
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [hn j (by omega) ω ω' (T.anti hj.le h), hε.known j (by omega) ω ω' (T.anti hj h)]

theorem known_energy (hn : ∀ k < K, T.Known k (n k)) {k : ℕ} (hk : k ≤ K) :
    T.Known k (energy n k) := fun ω ω' h =>
  sum_congr rfl fun j hj => by
    have hj := mem_range.mp hj
    rw [hn j (by omega) ω ω' (T.anti hj.le h)]

/-- One step of the exponential supermartingale. -/
theorem step_le {a c s e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : 0 ≤ s) (he : 1/4 ≤ e) (S : ℝ) :
    Real.exp ((S+s)/400) * (100 - (a + c + s*e)) ≤
      Real.exp (S/400) * (100 - a) - Real.exp ((S+s)/400) * c := by
  have h1 : Real.exp ((S+s)/400) = Real.exp (S/400) * Real.exp (s/400) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (s/400) * (1 - s/400) ≤ 1 := by
    have h3 := Real.add_one_le_exp (-(s/400))
    have h4 : Real.exp (s/400) * Real.exp (-(s/400)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s/400)]
  have h5 : Real.exp (s/400) * (100 - a - s/4) ≤ 100 - a := by
    have h6 : 100 - a - s/4 ≤ (100 - a) * (1 - s/400) := by nlinarith
    calc _ ≤ Real.exp (s/400) * ((100 - a) * (1 - s/400)) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = (100 - a) * (Real.exp (s/400) * (1 - s/400)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by linarith) h2
  have h7 : s/4 ≤ s*e := by nlinarith
  rw [h1]
  have h8 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (S/400)).le
  have h9 : Real.exp (S/400) * Real.exp (s/400) * (100 - (a + c + s*e)) ≤
      Real.exp (S/400) * Real.exp (s/400) * (100 - a - s/4 - c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

open scoped Classical in
/-- The coefficients up to the first time when the bound fails. -/
def halted (ε : ℕ → Ω → ℝ) (n : ℕ → Ω → I → ℝ) (B : ℝ) (k : ℕ) (ω : Ω) : I → ℝ :=
  if ∀ l ≤ k, ∑ i, walk ε n l ω i ^ 2 ≤ B ∧ ∑ i, n l ω i ^ 2 ≤ 16 * B then n k ω else 0

omit [Fintype Ω] in
theorem halted_walk {k : ℕ} {ω : Ω}
    (h : ∀ l < k, ∑ i, walk ε n l ω i ^ 2 ≤ B ∧ ∑ i, n l ω i ^ 2 ≤ 16 * B) :
    walk ε (halted ε n B) k ω = walk ε n k ω := by
  ext i
  refine sum_congr rfl fun j hj => ?_
  rw [halted, ite_eq_left fun l hl => h l (hl.trans_lt (mem_range.mp hj))]

theorem halted_le (hε : Noise T K ε) (hB : 0 < B) {k : ℕ} (hk : k ≤ K) (ω : Ω) :
    ∑ i, walk ε (halted ε n B) k ω i ^ 2 ≤ 100 * B := by
  induction k with
  | zero => simp [walk]; positivity
  | succ k ih =>
    by_cases h : ∀ l ≤ k, ∑ i, walk ε n l ω i ^ 2 ≤ B ∧ ∑ i, n l ω i ^ 2 ≤ 16 * B
    · simp only [walk_succ]
      rw [halted_walk fun l hl => h l hl.le]
      have h1 : halted ε n B k ω = n k ω := ite_eq_left h
      rw [h1]
      obtain ⟨h2,h3⟩ := h k le_rfl
      have h4 := hε.upper k (by omega) ω
      calc _ ≤ ∑ i, (2 * walk ε n k ω i ^ 2 + 2 * (ε k ω ^ 2 * n k ω i ^ 2)) :=
            sum_le_sum fun i _ => by nlinarith [sq_nonneg (walk ε n k ω i - n k ω i * ε k ω)]
        _ = 2 * ∑ i, walk ε n k ω i ^ 2 + 2 * (ε k ω ^ 2 * ∑ i, n k ω i ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
        _ ≤ _ := by
            have : ε k ω ^ 2 * ∑ i, n k ω i ^ 2 ≤ 9/4 * (16 * B) :=
              mul_le_mul h4 h3 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
            linarith
    · have h1 : halted ε n B k ω = 0 := ite_eq_right h
      simp only [walk_succ, h1, Pi.zero_apply, zero_mul, add_zero]
      exact ih (by omega)

theorem known_halted (hε : Noise T K ε) (hn : ∀ k < K, T.Known k (n k)) (k : ℕ) (hk : k < K) :
    T.Known k (halted ε n B k) := fun ω ω' h => by
  have h1 (l : ℕ) (hl : l ≤ k) : walk ε n l ω = walk ε n l ω' :=
    known_walk hε hn (by omega) ω ω' (T.anti hl h)
  have h2 (l : ℕ) (hl : l ≤ k) : n l ω = n l ω' := hn l (by omega) ω ω' (T.anti hl h)
  have h3 : (∀ l ≤ k, ∑ i, walk ε n l ω i ^ 2 ≤ B ∧ ∑ i, n l ω i ^ 2 ≤ 16 * B) ↔
      ∀ l ≤ k, ∑ i, walk ε n l ω' i ^ 2 ≤ B ∧ ∑ i, n l ω' i ^ 2 ≤ 16 * B :=
    forall₂_congr fun l hl => by rw [h1 l hl, h2 l hl]
  rw [halted, halted]
  simp only [h3, h2 k le_rfl]

/-- The mean of the exponential of the halted energy. -/
theorem mean_exp_le (hε : Noise T K ε) (hn : ∀ k < K, T.Known k (n k)) (hB : 0 < B) {k : ℕ}
    (hk : k ≤ K) : T.mean (fun ω => Real.exp (energy (halted ε n B) k ω/B/400) *
      (100 - (∑ i, walk ε (halted ε n B) k ω i ^ 2)/B)) ≤ 100 := by
  induction k with
  | zero => simp [walk, energy, Schatten.Tree.mean, ← sum_mul, T.total]
  | succ k ih =>
    refine le_trans ?_ (ih (by omega))
    have hk' : k < K := by omega
    set m := halted ε n B
    have hm : ∀ k < K, T.Known k (m k) := known_halted hε hn
    let Y : Ω → ℝ := fun ω => Real.exp ((energy m k ω/B + (∑ i, m k ω i ^ 2)/B)/400) *
      (2 * (∑ i, walk ε m k ω i * m k ω i)/B)
    have hY : T.Known k Y := fun ω ω' h => by
      simp only [Y, known_energy hm hk'.le ω ω' h, known_walk hε hm hk'.le ω ω' h, hm k hk' ω ω' h]
    have h1 := hε.center k hk' Y hY
    rw [← sub_zero (T.mean fun ω => Real.exp (energy m k ω/B/400) * _), ← h1, Schatten.Tree.mean, Schatten.Tree.mean,
      Schatten.Tree.mean, ← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (T.pos ω).le
    have h2 : energy m (k+1) ω/B = energy m k ω/B + (∑ i, m k ω i ^ 2)/B := by
      rw [energy, sum_range_succ, add_div]; rfl
    have h3 : (∑ i, walk ε m (k+1) ω i ^ 2)/B = (∑ i, walk ε m k ω i ^ 2)/B +
        2 * (∑ i, walk ε m k ω i * m k ω i)/B * ε k ω + (∑ i, m k ω i ^ 2)/B * ε k ω ^ 2 := by
      have : ∑ i, walk ε m (k+1) ω i ^ 2 = ∑ i, walk ε m k ω i ^ 2 +
          2 * (∑ i, walk ε m k ω i * m k ω i) * ε k ω + (∑ i, m k ω i ^ 2) * ε k ω ^ 2 := by
        simp only [walk_succ, mul_sum, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this]; ring
    rw [h2, h3]
    by_cases h : ∀ l ≤ k, ∑ i, walk ε n l ω i ^ 2 ≤ B ∧ ∑ i, n l ω i ^ 2 ≤ 16 * B
    · have h4 : ∑ i, walk ε m k ω i ^ 2 ≤ B := by
        rw [halted_walk fun l hl => h l hl.le]; exact (h k le_rfl).1
      have h5 := step_le (a := (∑ i, walk ε m k ω i ^ 2)/B)
        (c := 2 * (∑ i, walk ε m k ω i * m k ω i)/B * ε k ω)
        (s := (∑ i, m k ω i ^ 2)/B) (e := ε k ω ^ 2)
        (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hB.le)
        ((div_le_one hB).mpr h4) (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hB.le) (hε.lower k hk' ω) (energy m k ω/B)
      refine h5.trans (le_of_eq ?_)
      simp only [Y]; ring
    · have h1 : m k ω = 0 := ite_eq_right h
      simp [h1, Y]

/-- The energy is comparable with a uniform bound of the walk. -/
theorem tail (hε : Noise T K ε) (hn : ∀ k < K, T.Known k (n k)) (hB : 0 < B) {O G : Ω → Prop}
    (hO : ∀ ω, ¬ O ω → ∀ k < K, n k ω = 0)
    (hG : ∀ ω, G ω → ∀ u ≤ K, ∑ i, walk ε n u ω i ^ 2 ≤ B) (Λ : ℝ) :
    prob T (fun ω => O ω ∧ G ω ∧ Λ * B < energy n K ω) ≤ 2 * Real.exp (-(Λ/400)) * prob T O := by
  classical
  have h1 := mean_exp_le hε hn hB le_rfl
  set m := halted ε n B
  let W : Ω → ℝ := fun ω => Real.exp (energy m K ω/B/400) * (100 - (∑ i, walk ε m K ω i ^ 2)/B)
  have hW : ∀ ω, 0 ≤ W ω := fun ω => mul_nonneg (Real.exp_pos _).le (by
    rw [sub_nonneg, div_le_iff₀ hB]; exact halted_le hε hB le_rfl ω)
  have h2 (ω : Ω) (h : ¬ O ω) : W ω = 100 := by
    have h3 (k : ℕ) (hk : k < K) : m k ω = 0 := by
      simp only [m, halted]
      split_ifs
      · exact hO ω h k hk
      · rfl
    have h4 : energy m K ω = 0 := sum_eq_zero fun j hj => by simp [h3 j (mem_range.mp hj)]
    have h5 : walk ε m K ω = 0 := by
      ext i
      exact sum_eq_zero fun j hj => by simp [h3 j (mem_range.mp hj)]
    simp [W, h4, h5]
  have h3 : ∑ ω with O ω, T.weight ω * W ω ≤ 100 * prob T O := by
    have h4 : T.mean W = ∑ ω with O ω, T.weight ω * W ω + ∑ ω with ¬ O ω, T.weight ω * 100 := by
      rw [Schatten.Tree.mean, ← sum_filter_add_sum_filter_not univ O]
      congr 1
      exact sum_congr rfl fun ω hω => by rw [h2 ω (mem_filter.mp hω).2]
    have h5 : prob T O + ∑ ω with ¬ O ω, T.weight ω = 1 := by
      rw [← T.total, prob_eq, sum_filter_add_sum_filter_not]
    rw [← sum_mul] at h4
    have h6 : T.mean W ≤ 100 := h1
    linarith
  have h4 (ω : Ω) (hg : G ω) (hΛ : Λ * B < energy n K ω) : 99 * Real.exp (Λ/400) ≤ W ω := by
    have h5 : ∀ l < K, ∑ i, walk ε n l ω i ^ 2 ≤ B ∧ ∑ i, n l ω i ^ 2 ≤ 16 * B := fun l hl => by
      have h6 := hG ω hg l hl.le
      have h7 := hG ω hg (l+1) hl
      refine ⟨h6, ?_⟩
      have h8 := hε.lower l hl ω
      have h9 : ε l ω ^ 2 * ∑ i, n l ω i ^ 2 ≤ 4 * B := by
        calc _ = ∑ i, (walk ε n (l+1) ω i - walk ε n l ω i)^2 := by
              rw [mul_sum]
              exact sum_congr rfl fun i _ => by rw [walk_succ]; ring
          _ ≤ ∑ i, (2 * walk ε n (l+1) ω i ^ 2 + 2 * walk ε n l ω i ^ 2) := sum_le_sum fun i _ => by
              nlinarith [sq_nonneg (walk ε n (l+1) ω i + walk ε n l ω i)]
          _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
      have h10 : 0 ≤ ∑ i, n l ω i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have h6 : energy m K ω = energy n K ω := sum_congr rfl fun j hj => by
      have : m j ω = n j ω :=
        ite_eq_left fun l hl => h5 l (hl.trans_lt (mem_range.mp hj))
      rw [this]
    have h7 : (∑ i, walk ε m K ω i ^ 2)/B ≤ 1 := by
      rw [div_le_one hB, halted_walk h5]; exact hG ω hg K le_rfl
    have h8 : Real.exp (Λ/400) ≤ Real.exp (energy m K ω/B/400) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
      rw [h6, le_div_iff₀ hB]; exact hΛ.le
    calc 99 * Real.exp (Λ/400) ≤ 99 * Real.exp (energy m K ω/B/400) := by linarith
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h5 : prob T (fun ω => O ω ∧ G ω ∧ Λ * B < energy n K ω) * (99 * Real.exp (Λ/400)) ≤
      100 * prob T O := by
    refine le_trans ?_ h3
    rw [prob_eq, sum_mul]
    refine (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h4 ω (mem_filter.mp hω).2.2.1
      (mem_filter.mp hω).2.2.2) (T.pos ω).le).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ h => h.1)
      fun ω _ _ => mul_nonneg (T.pos ω).le (hW ω)
  have h6 : Real.exp (-(Λ/400)) * Real.exp (Λ/400) = 1 := by rw [← Real.exp_add]; simp
  have h7 := prob_nonneg T O
  have h8 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(Λ/400))).le
  have h9 : 0 ≤ Real.exp (-(Λ/400)) * prob T O := mul_nonneg (Real.exp_pos _).le h7
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
