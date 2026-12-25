module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Stable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot

/-! The rigidity of the mass of four labels for a boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Finset Filter MeasureTheory
open scoped Topology ComplexConjugate
open Duration (Window window windowed spread windowed_re push push_nonneg tendsto_table windowed_nonneg
  window_add window_smul continuous_spread)
open Decay.Graph.State (mass)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {P : Multiset Window} {U W : Window}

/-- The coefficient of the order `n` of the mass of four labels in the window `U + t W`. -/
def share (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P : Multiset Window)
    (U W : Window) (n : ℕ) : ℝ :=
  windowed i j ν P (Multiset.replicate n W + Multiset.replicate (4 - n) U) /
    ((4 - n).factorial * n.factorial)

theorem share_limit (h : Threshold.BoundaryState β ν) (L : List Window) (U W : Window) (n : ℕ) :
    Tendsto (fun k => part Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (L.map (push (dyadicProjection k))) (push (dyadicProjection k) U) (push (dyadicProjection k) W) n)
        atTop (𝓝 (share i j ν (L : Multiset Window) U W n)) := by
  have ht := tendsto_table (i := i) (j := j) h (L : Multiset Window)
    (Multiset.replicate n W + Multiset.replicate (4 - n) U)
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_coe] at ht
  exact ht.div_const _

theorem share_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hP : ∀ f ∈ P, 0 ≤ f)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (n : ℕ) : 0 ≤ share i j ν P U W n := by
  refine div_nonneg (windowed_nonneg h hij hP fun f hf => ?_) (by positivity)
  rcases Multiset.mem_add.mp hf with hf | hf
  · exact Multiset.eq_of_mem_replicate hf ▸ hW
  · exact Multiset.eq_of_mem_replicate hf ▸ hU

/-- The last coefficient is controlled by the first three ones. -/
theorem share_rigid (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : P.card = 4)
    (hP : ∀ f ∈ P, 0 ≤ f) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    0 ≤ lack (share i j ν P U W) ∧
      share i j ν P U W 0 - 4 * √(lack (share i j ν P U W)) ≤ share i j ν P U W 4 := by
  induction P using Quotient.inductionOn with | _ L
  have ht (n : ℕ) := share_limit (i := i) (j := j) h L U W n
  have hl := (((ht 1).pow 2).sub (((ht 0).const_mul 2).mul (ht 1))).add (((ht 0).pow 2).const_mul 4)
    |>.sub (((ht 0).const_mul 2).mul (ht 2))
  suffices hk : ∀ k, 0 ≤ lack (part Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (L.map (push (dyadicProjection k))) (push (dyadicProjection k) U) (push (dyadicProjection k) W)) ∧
      _ from ⟨ge_of_tendsto' hl fun k => (hk k).1,
        le_of_tendsto_of_tendsto' ((ht 0).sub ((hl.sqrt).const_mul 4)) (ht 4) fun k => (hk k).2⟩
  intro k
  have h1 : ∀ f ∈ L.map (push (dyadicProjection k)), 0 ≤ f := fun f hf => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
    exact push_nonneg _ (hP w hw)
  have hn (n : ℕ) : 0 ≤ part Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (L.map (push (dyadicProjection k))) (push (dyadicProjection k) U)
        (push (dyadicProjection k) W) n := by
    refine div_nonneg (Product.table_nonneg hij (fun _ => h.pos.le) (by simpa using h1)
      fun f hf => ?_) (by positivity)
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact Multiset.eq_of_mem_replicate hf ▸ push_nonneg _ hW
    · exact Multiset.eq_of_mem_replicate hf ▸ push_nonneg _ hU
  exact rigid (quartic_splits (u := Prod.fst) (v := torusTarget (dyadicProjection k))
    (J := fun _ => β) (fun _ => h.pos.le) hij (by simpa using hc) h1 (push_nonneg _ hW)) (hn 0) (hn 4)

/-- The mass of four labels in the window `U + t W`. -/
theorem share_sum (hc : P.card = 4) (U W : Window) (t : ℝ) :
    mass i j ν (U + t • W) P = ∑ n ∈ range 5, t ^ n * share i j ν P U W n := by
  have hi (M : Multiset Window) : Integrable (fun σ => (spread i j P M σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (continuous_spread i j P M)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1 (σ : SpinConfiguration N) :
      (spread i j P (Multiset.replicate 4 (U + t • W)) σ).re = ∑ n ∈ range 5, t ^ n * (4).choose n *
        (spread i j P (Multiset.replicate n W + Multiset.replicate (4 - n) U) σ).re := by
    have h2 : spread i j P (Multiset.replicate 4 (U + t • W)) σ = ∑ n ∈ range 5,
        ((t ^ n * (4).choose n : ℝ) : ℂ) *
          spread i j P (Multiset.replicate n W + Multiset.replicate (4 - n) U) σ := by
      simp only [spread, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate, window_add, window_smul, map_add, map_mul, Complex.conj_ofReal]
      rw [add_comm (conj (window i j U σ)), add_pow, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [h2, Complex.re_sum]
    exact sum_congr rfl fun n _ => Complex.re_ofReal_mul _ _
  rw [mass, hc, windowed_re]
  simp only [h1]
  rw [integral_finsetSum _ fun n _ => (hi _).const_mul _, sum_div]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  rw [integral_const_mul, ← windowed_re, share]
  have h3 : ((4).choose n : ℝ) * (n.factorial * (4 - n).factorial) = (4).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 4) (k := n) (by omega)
    rw [mul_assoc] at this
    exact_mod_cast this
  have h4 : (0:ℝ) < n.factorial := by positivity
  have h5 : (0:ℝ) < (4 - n).factorial := by positivity
  have h6 : (0:ℝ) < (4).factorial := by positivity
  rw [← mul_div_assoc, div_eq_div_iff h6.ne' (by positivity), ← h3]
  ring

theorem share_zero (hc : P.card = 4) (U W : Window) : share i j ν P U W 0 = mass i j ν U P := by
  rw [share, mass, hc]; simp

theorem share_four (hc : P.card = 4) (U W : Window) : share i j ν P U W 4 = mass i j ν W P := by
  rw [share, mass, hc]; simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
