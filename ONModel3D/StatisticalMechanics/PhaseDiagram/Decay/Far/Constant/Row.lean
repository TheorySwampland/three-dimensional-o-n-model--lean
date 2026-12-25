module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Result

/-! Tables of nonnegative labels below one common window are bounded row by row, with the
factorial of the order. A pair of equal signed legs costs at most the pair of its bulk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window windowed two slot slot_apply windowed_nonneg)
open Duration.Power (windowed_flip)
open Ratio (wave)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem mass_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {U : Window} (hU : 0 ≤ U)
    (P : Multiset Window) (hP : ∀ f ∈ P, 0 ≤ f) :
    Graph.State.mass i j ν U P ≤ (P.map fun f => two i j ν f U).prod := by
  induction P using Multiset.induction_on with
  | empty => simp [Graph.State.mass, Duration.windowed_zero]
  | cons f P ih =>
    have hf := hP f (Multiset.mem_cons_self _ _)
    have hP' : ∀ g ∈ P, 0 ≤ g := fun g hg => hP g (Multiset.mem_cons_of_mem hg)
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine (Backward.mass_cons_le h hij hU hf hP').trans (mul_le_mul_of_nonneg_left (ih hP') ?_)
    exact windowed_nonneg h hij (by simpa using hf) (by simpa using hU)

/-- The row bound with all negative labels below one window. -/
theorem table_row (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {U : Window} (hU : 0 ≤ U)
    {P M : Multiset Window} (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ g ∈ M, 0 ≤ g ∧ g ≤ U)
    (hc : P.card = M.card) : windowed i j ν P M ≤
      P.card.factorial * (P.map fun f => two i j ν f U).prod := by
  have h1 := Duration.replace_le (Duration.positive h hij) hP hU M hM 0 (by simp)
  rw [add_zero, add_zero, ← hc] at h1
  have h2 := mass_le h hij hU P hP
  rw [Graph.State.mass, div_le_iff₀ (by positivity)] at h2
  exact h1.trans (h2.trans_eq (mul_comm _ _))

/-- The absolute value of a Laplace window. -/
def bulk (n : ℕ) : Window := half true n + half false n

theorem bulk_nonneg (n : ℕ) : 0 ≤ bulk n := add_nonneg (half_nonneg _ _) (half_nonneg _ _)

theorem bulk_apply (n : ℕ) (x : Site) : bulk n x = |wave n x| := by
  rw [bulk, Finsupp.add_apply, half_apply, half_apply, Bool.cond_true, Bool.cond_false]
  rcases le_total 0 (wave n x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

theorem pair_signed (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P Q : Multiset Window}
    (hP : ∀ f ∈ P, 0 ≤ f) (hQ : ∀ f ∈ Q, 0 ≤ f) (n : ℕ) :
    |windowed i j ν P (wave n ::ₘ wave n ::ₘ Q)| ≤ windowed i j ν P (bulk n ::ₘ bulk n ::ₘ Q) := by
  have key (a b : Window) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ windowed i j ν P (a ::ₘ b ::ₘ Q) :=
    windowed_nonneg h hij hP (by simpa using ⟨ha, hb, hQ⟩)
  have hs (s : Bool) := half_nonneg s n
  let B (a b : Window) := windowed i j ν P (a ::ₘ b ::ₘ Q)
  have hl (a b c : Window) (r : ℝ) : B (a + r • b) c = B a c + r * B b c := by
    simp only [B, ← slot_apply, map_add, map_smul, smul_eq_mul]
  have hc (a b : Window) : B a b = B b a := by simp only [B, Multiset.cons_swap]
  have expand (r : ℝ) : B (half true n + r • half false n) (half true n + r • half false n) =
      B (half true n) (half true n) + 2 * r * B (half true n) (half false n) +
        r ^ 2 * B (half false n) (half false n) := by
    rw [hl, hc (half true n), hc (half false n) (_ + _), hl, hl, hc (half false n) (half true n)]
    ring
  have e1 : wave n = half true n + (-1 : ℝ) • half false n := by rw [wave_half]; module
  have e2 : bulk n = half true n + (1 : ℝ) • half false n := by rw [bulk, one_smul]
  have g1 := key _ _ (hs true) (hs true)
  have g2 := key _ _ (hs true) (hs false)
  have g3 := key _ _ (hs false) (hs false)
  change |B (wave n) (wave n)| ≤ B (bulk n) (bulk n)
  rw [e1, e2, expand, expand]
  change 0 ≤ B _ _ at g1 g2 g3
  rw [abs_le]
  constructor <;> linarith

/-- The row bound for a table with a signed pair on the negative side. -/
theorem pair_row (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {U : Window} (hU : 0 ≤ U)
    {P Q : Multiset Window} (hP : ∀ f ∈ P, 0 ≤ f ∧ f ≤ U) (hQ : ∀ f ∈ Q, 0 ≤ f)
    (hc : P.card = Q.card + 2) (n : ℕ) {A B : ℝ} (hA : ∀ f ∈ Q, two i j ν f U ≤ A)
    (hB : two i j ν (bulk n) U ≤ B) (hA0 : 0 ≤ A) :
    |windowed i j ν P (wave n ::ₘ wave n ::ₘ Q)| ≤ P.card.factorial * (B ^ 2 * A ^ Q.card) := by
  have h0 {f : Window} (hf : 0 ≤ f) : 0 ≤ two i j ν f U :=
    windowed_nonneg h hij (by simpa using hf) (by simpa using hU)
  refine (pair_signed h hij (fun f hf => (hP f hf).1) hQ n).trans ?_
  rw [windowed_flip]
  refine (table_row h hij hU (by simpa using ⟨bulk_nonneg n, hQ⟩) hP (by simp [hc])).trans ?_
  rw [show (bulk n ::ₘ bulk n ::ₘ Q).card = P.card by simp [hc]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc, sq]
  have h1 : (Q.map fun f => two i j ν f U).prod ≤ A ^ Q.card := by
    clear hc
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons f Q ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_le_mul (hA f (Multiset.mem_cons_self _ _))
        (ih (fun g hg => hQ g (Multiset.mem_cons_of_mem hg)) fun g hg =>
          hA g (Multiset.mem_cons_of_mem hg)) ?_ hA0
      refine Multiset.prod_nonneg fun a ha => ?_
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp ha
      exact h0 (hQ g (Multiset.mem_cons_of_mem hg))
  refine mul_le_mul (mul_le_mul hB hB (h0 (bulk_nonneg n)) ((h0 (bulk_nonneg n)).trans hB)) h1 ?_
    (mul_self_nonneg B)
  refine Multiset.prod_nonneg fun a ha => ?_
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp ha
  exact h0 (hQ g hg)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
