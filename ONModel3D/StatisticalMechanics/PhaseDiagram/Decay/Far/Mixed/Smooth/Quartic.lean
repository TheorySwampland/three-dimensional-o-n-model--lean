module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.State

/-! The middle coefficient for two smoothed pairs. In the real-rooted quartic
of replica/reserve.md every pair of roots has a complementary pair, so the
normalized middle coefficient dominates the geometric mean of the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

section Root
open Polynomial

theorem four_roots {S : Multiset ℝ} (h : S.card = 4) : ∃ a b c d, S = a ::ₘ b ::ₘ c ::ₘ {d} := by
  have ne {S : Multiset ℝ} (hs : 0 < S.card) : S ≠ 0 := by
    intro h
    simp [h] at hs
  have grab {S : Multiset ℝ} (h : S ≠ 0) : ∃ x T, S = x ::ₘ T := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨x, Multiset.exists_cons_of_mem hx⟩
  obtain ⟨a, S, rfl⟩ := grab (ne (S := S) (by omega))
  rw [Multiset.card_cons] at h
  obtain ⟨b, S, rfl⟩ := grab (ne (S := S) (by omega))
  rw [Multiset.card_cons] at h
  obtain ⟨c, S, rfl⟩ := grab (ne (S := S) (by omega))
  rw [Multiset.card_cons] at h
  obtain ⟨d, S, rfl⟩ := grab (ne (S := S) (by omega))
  rw [Multiset.card_cons] at h
  exact ⟨a, b, c, d, by rw [Multiset.card_eq_zero.mp (show S.card = 0 by omega), Multiset.cons_zero]⟩

theorem quartic_eval (a : ℕ → ℝ) (t : ℝ) : (quartic a).eval t =
    a 0 + a 1 * t + a 2 * t ^ 2 + a 3 * t ^ 3 + a 4 * t ^ 4 := by
  simp [quartic, Finset.sum_range_succ]

theorem quartic_middle {a : ℕ → ℝ} (hs : (quartic a).Splits) (hp : ∀ k, 0 ≤ a k) :
    6 * √(a 0 * a 4) ≤ a 2 := by
  rcases (hp 4).eq_or_lt with h4 | h4
  · rw [← h4, mul_zero, Real.sqrt_zero, mul_zero]
    exact hp _
  have hd : (quartic a).natDegree = 4 := le_antisymm (quartic_degree _) (le_natDegree_of_ne_zero
    (by rw [quartic_coeff a (by norm_num)]; exact h4.ne'))
  have hl : (quartic a).leadingCoeff = a 4 := by
    rw [leadingCoeff, hd, quartic_coeff a (by norm_num)]
  obtain ⟨b, c, d, e, he⟩ := four_roots (hs.natDegree_eq_card_roots.symm.trans hd)
  have h1 (x : ℝ) : a 0 + a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3 + a 4 * x ^ 4 =
      a 4 * ((x - b) * ((x - c) * ((x - d) * (x - e)))) := by
    rw [← quartic_eval, hs.eval_eq_prod_roots x, hl, he]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
  have hneg {x : ℝ} (hx : x ∈ (quartic a).roots) : x ≤ 0 := by
    have hz := isRoot_of_mem_roots hx
    rw [IsRoot.def, quartic_eval] at hz
    by_contra! hx
    have h0 : 0 < a 0 + a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3 + a 4 * x ^ 4 := by
      have := hp 0
      have := hp 1
      have := hp 2
      have := hp 3
      positivity
    exact h0.ne' hz
  have nb : b ≤ 0 := hneg (by simp [he])
  have nc : c ≤ 0 := hneg (by simp [he])
  have nd : d ≤ 0 := hneg (by simp [he])
  have ne : e ≤ 0 := hneg (by simp [he])
  have h0 : a 0 = a 4 * (b * c * d * e) := by linear_combination h1 0
  have h2 : a 2 = a 4 * (b * c + d * e + (b * d + c * e) + (b * e + c * d)) := by
    linear_combination (h1 1 + h1 (-1)) / 2 - h0
  have pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x * y = b * c * d * e) :
      2 * √(a 0 * a 4) ≤ a 4 * (x + y) := by
    have hh : √(a 0 * a 4) ≤ a 4 * (x + y) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [h0, ← he]
      nlinarith only [sq_nonneg (a 4 * (x - y))]
    linarith
  have m₁ := pair (mul_nonneg_of_nonpos_of_nonpos nb nc) (mul_nonneg_of_nonpos_of_nonpos nd ne)
    (by ring)
  have m₂ := pair (mul_nonneg_of_nonpos_of_nonpos nb nd) (mul_nonneg_of_nonpos_of_nonpos nc ne)
    (by ring)
  have m₃ := pair (mul_nonneg_of_nonpos_of_nonpos nb ne) (mul_nonneg_of_nonpos_of_nonpos nc nd)
    (by ring)
  linarith

end Root

/-- Pass the geometric mean estimate to the boundary state. -/
theorem share_middle (h : BoundaryState β ν) (hij : i ≠ j) {P : Multiset Window} {U W : Window}
    (hP : ∀ f ∈ P, 0 ≤ f) (hc : P.card = 4) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    6 * √(Graph.State.mass i j ν U P * Graph.State.mass i j ν W P) ≤ share i j ν P U W 2 := by
  rw [← share_zero hc U W, ← share_four hc U W]
  induction P using Quotient.inductionOn with | _ L
  have ht (n : ℕ) := share_limit (i := i) (j := j) h L U W n
  refine le_of_tendsto_of_tendsto' (((ht 0).mul (ht 4)).sqrt.const_mul 6) (ht 2) fun k => ?_
  have h1 : ∀ f ∈ L.map (Duration.push (dyadicProjection k)), 0 ≤ f := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact Duration.push_nonneg _ (hP g hg)
  refine quartic_middle (quartic_splits (fun _ => h.pos.le) hij (by simpa using hc) h1
    (Duration.push_nonneg _ hW)) (fun n => ?_)
  refine div_nonneg (Product.table_nonneg hij (fun _ => h.pos.le) (by simpa using h1)
    fun f hf => ?_) (by positivity)
  rcases Multiset.mem_add.mp hf with hf | hf
  · exact Multiset.eq_of_mem_replicate hf ▸ Duration.push_nonneg _ hW
  · exact Multiset.eq_of_mem_replicate hf ▸ Duration.push_nonneg _ hU

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
