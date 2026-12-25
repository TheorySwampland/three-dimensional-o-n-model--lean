module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Root

/-! The factorial-square bound on a single circle, non-gaussianity/nullcone/weight.md
(8). The bound holds also for marks in different tubes and for marks on both sides of
the reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b k g₀ p : ℕ} {U : Finset Cell}

/-- Growth of the constants for individual permutations in the Newton edge bound. -/
def Factorial (H : ℕ → ℝ) : Prop := ∃ C : ℝ, 1 ≤ C ∧
  ∀ p : ℕ, |H (p + 2)| ≤ C ^ (p + 1) * p.factorial

theorem insertion_nonneg (hα : 0 < α) : 0 ≤ insertion α := by
  have := Real.log_pos one_lt_two
  unfold insertion
  positivity

theorem cost_growth (hα : 0 < α) (hH : Factorial H) (b : ℕ) (A : ℝ) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ p : ℕ, |H (p + 2)| * A ^ 2 *
      ((2 ^ b) ^ 2 * (insertion α ^ p * ((2 : ℕ).ascFactorial p : ℝ))) ≤
        B ^ (p + 1) * (p.factorial : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := hH
  let K := max 1 (A ^ 2 * (2 ^ b) ^ 2)
  let L := max 1 (2 * insertion α)
  have hK : 1 ≤ K := le_max_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hL0 := zero_le_one.trans hL
  have hi := insertion_nonneg hα
  refine ⟨max 2 (C * K * L), le_max_left _ _, fun p => ?_⟩
  have h1 : ((2 : ℕ).ascFactorial p : ℝ) ≤ p.factorial * (2 : ℝ) ^ p := by
    exact_mod_cast Nat.ascFactorial_le_factorial_mul_pow 2 p
  have h2 : A ^ 2 * (2 ^ b) ^ 2 ≤ K ^ (p + 1) :=
    (le_max_right _ _).trans (le_self_pow₀ hK (by omega))
  have h3 : (2 * insertion α) ^ p ≤ L ^ (p + 1) :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans (pow_le_pow_right₀ hL (by omega))
  calc
    _ ≤ (C ^ (p + 1) * p.factorial) * A ^ 2 *
        ((2 ^ b) ^ 2 * (insertion α ^ p * (p.factorial * (2 : ℝ) ^ p))) := by
      gcongr
      exact h p
    _ = (C ^ (p + 1) * (A ^ 2 * (2 ^ b) ^ 2) * (2 * insertion α) ^ p) *
        (p.factorial : ℝ) ^ 2 := by rw [mul_pow 2]; ring
    _ ≤ (C ^ (p + 1) * K ^ (p + 1) * L ^ (p + 1)) * (p.factorial : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      gcongr
      exact le_max_right _ _

theorem shared_le (T : Soup α H D b) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (w w' : Tag k) (hp : Fintype.card (w.Mark ⊕ w'.Mark) = p + 2) :
    ∀ᶠ t in refineLimit, shared T g₀ U w w' t ≤ |H (p + 2)| * size g₀ U ^ 2 *
      ((2 ^ b) ^ 2 * (insertion α ^ p * ((2 : ℕ).ascFactorial p : ℝ))) := by
  filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀),
    tendsto_first.eventually (eventually_ge_atTop 1), fine k,
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht ha hf hg
  have h1 (x) (hx : x ∈ t.cells k g₀ U) (i : Fin k) : tube t.g (t.level k i) x ⊆ half D b t.g :=
    tube_half hb hg (ht.trans (t.interval i).1) hU (t.cells_sub _ _ _ hx)
  have h2 (x) (hx : x ∈ t.cells k g₀ U) : x ∈ half D b t.g := h1 x hx (w.scale w.root) self_mem_tube
  refine (sum_le_sum fun x hx => sum_le_sum fun x' hx' =>
    loops_le (r := w.root) (s := w.scale) (r' := w'.root) (s' := w'.scale) T (hb.trans hg)
      (fun i => ha.trans (t.interval i).1) (fun i => by have := (t.interval i).2; omega)
      (h2 x hx) (h2 x' hx') (h1 x hx) (h1 x' hx') hp).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hi := insertion_nonneg T.pos
  calc _ = |H (p + 2)| * size t.g (t.cells k g₀ U) ^ 2 *
        ((2 ^ b) ^ 2 * (insertion α ^ p * ((2 : ℕ).ascFactorial p : ℝ))) := by rw [size]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (size_nonneg _ _) (size_cells hg k U) 2) (abs_nonneg _)) (by positivity)

/-- The strict bound leaves room for returning to the finite graph at any finite
collection of orders after fixing the mesh. -/
theorem growth (T : Soup α H D b) (hH : Factorial H) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ k p : ℕ, ∀ w w' : Tag k, Fintype.card (w.Mark ⊕ w'.Mark) = p + 2 →
      ∀ᶠ t in refineLimit, complete T g₀ U w w' t < B ^ (p + 1) * (p.factorial : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := cost_growth T.pos hH b (size g₀ U)
  refine ⟨C + 1, by linarith, fun k p w w' hp => ?_⟩
  have h1 : C ^ (p + 1) * (p.factorial : ℝ) ^ 2 < (C + 1) ^ (p + 1) * (p.factorial : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)) (by positivity)
  filter_upwards [shared_le T hb hU w w' hp,
    (tendsto_complete T hb hU w w').eventually_lt_const (sub_pos.mpr h1)] with t ht h'
  linarith [ht.trans (h p)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
