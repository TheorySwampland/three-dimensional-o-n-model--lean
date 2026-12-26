module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Cell

/-! The full contribution of placements with two touching cells is small.
Each lattice tuple contributes at most once and its two corresponding sites lie
in a thin coordinate strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State

open Finset MeasureTheory Filter
open Fat
open Mark (Converges Masses)
open Duration (cellMass Crowded)
open scoped Classical ENNReal Topology

variable {V : Type} [Fintype V] {g R D : ℕ} {z : V → Cell} {x : V → Site} {κ : ℝ}
  {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j m : Fin N} {L : Filter (ℕ × ℕ)} {M : Masses}

/-- The product of the cell windows at a tuple of sites. -/
def windows (g R : ℕ) (z : V → Cell) (x : V → Site) :=
  ∏ v, bump g (z v) (Tensor.point R (x v))

theorem windows_nonneg (g R : ℕ) (z : V → Cell) (x : V → Site) : 0 ≤ windows g R z x :=
  prod_nonneg fun _ _ => bump_nonneg _ _ _

theorem sum_windows (A : Finset (V → Cell)) (g R : ℕ) (x : V → Site) :
    ∑ z ∈ A, windows g R z x ≤ 1 := by
  by_cases h : ∃ z ∈ A, windows g R z x ≠ 0
  · obtain ⟨z, hz, h0⟩ := h
    rw [sum_eq_single_of_mem z hz]
    · exact prod_le_one₀ (fun _ _ => bump_nonneg _ _ _) fun _ _ => bump_le_one _ _ _
    · intro z' _ hne
      by_contra h'
      refine hne (funext fun v => bump_unique (g := g) (y := Tensor.point R (x v)) ?_ ?_)
      · exact fun hb => h' (prod_eq_zero (mem_univ v) hb)
      · exact fun hb => h0 (prod_eq_zero (mem_univ v) hb)
  · push Not at h
    rw [sum_eq_zero h]
    exact zero_le_one

theorem crowded (hR : 0 < R) (hκ : 2 * side g ≤ κ) (hz : ¬ Apart z)
    (hx : windows g R z x ≠ 0) : Crowded κ R x := by
  unfold Apart at hz
  push Not at hz
  obtain ⟨v, w, hvw, hgap⟩ := hz
  refine ⟨v, w, hvw, 0, ?_⟩
  have h1 (u : V) : bump g (z u) (Tensor.point R (x u)) ≠ 0 :=
    fun hu => hx (prod_eq_zero (mem_univ u) hu)
  have h2 (u : V) : side g * z u 0 ≤ (x u 0 : ℝ) / R ∧
      (x u 0 : ℝ) / R ≤ side g * z u 0 + side g := bump_room (h1 u) 0
  have h3 := natAbs_le_gap (z v) (z w) 0
  have h4 : (z v 0 : ℝ) ≤ z w 0 + 1 := by exact_mod_cast (show z v 0 ≤ z w 0 + 1 by omega)
  have h5 : (z w 0 : ℝ) ≤ z v 0 + 1 := by exact_mod_cast (show z w 0 ≤ z v 0 + 1 by omega)
  have hs := (side_pos g).le
  have h6 := mul_le_mul_of_nonneg_left h4 hs
  have h7 := mul_le_mul_of_nonneg_left h5 hs
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← div_le_iff₀ hr, ← abs_of_pos hr, ← abs_div, sub_div]
  exact abs_le.mpr ⟨by linarith [(h2 w).2, (h2 v).1], by linarith [(h2 v).2, (h2 w).1]⟩

theorem touching_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (D : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (σ : Equiv.Perm V) (A : Finset (V → Cell))
    (hA : ∀ z ∈ A, ¬ Apart z) (hR : 0 < R) (hκ : 2 * side g ≤ κ) (k : ℕ) :
    ∑ z ∈ A, cellMass h i j D R k g V e z σ ≤
    ∑ x ∈ Fintype.piFinset (fun _ : V => box ((4 * D + 1) * R)) with Crowded κ R x,
      (1 / (R : ℝ) ^ 3) ^ Fintype.card V *
        (Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) / double i j ν R ^ Fintype.card V) := by
  simp only [cellMass]
  rw [sum_comm, sum_filter]
  refine sum_le_sum fun x _ => ?_
  let F := (1 / (R : ℝ) ^ 3) ^ Fintype.card V *
    (Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) / double i j ν R ^ Fintype.card V)
  have hF : 0 ≤ F := mul_nonneg (by positivity)
    (div_nonneg (Circle.load_nonneg h hij _ _ _) (pow_nonneg ((Growth.profile h hij).double_pos R).le _))
  have h1 (z : V → Cell) :
      (∏ v, bump g (z v) (Tensor.point R (x v)) / (R : ℝ) ^ 3) *
        (Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) / double i j ν R ^ Fintype.card V) =
        windows g R z x * F := by
    rw [prod_div_distrib, prod_const, card_univ]
    unfold windows F
    rw [div_pow, one_pow]
    ring
  simp_rw [h1]
  rw [← sum_mul]
  split_ifs with hc
  · exact mul_le_of_le_one_left hF (sum_windows _ _ _ _)
  · rw [sum_eq_zero fun z hz => by
      by_contra h0
      exact hc (crowded hR hκ (hA z hz) h0), zero_mul]

/-- The mass of a single permutation in the touching cells tends to zero. -/
theorem touching_limit [NeBot L] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hm : m ≠ i) (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (hL : L ≤ lattice)
    (hc : Converges h i j D L M) {σ : Equiv.Perm V} (hσ : ∀ v, σ v ≠ v) :
    Tendsto (fun g => ∑ z ∈ (Fintype.piFinset fun _ : V => cube D g) with
      ¬ Apart z, M g V z σ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨κ, hκ, hs⟩ := Duration.load_slice h hij hm hjm hf (4 * D + 1)
    (Fintype.card V) (by omega) (half_pos hε)
  have h1 := tendsto_side.const_mul 2
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds hκ)] with g hg
  let A := (Fintype.piFinset fun _ : V => cube D g).filter fun z => ¬ Apart z
  have h2 := tendsto_finsetSum A fun z hz => hc g V z σ
    (Fintype.mem_piFinset.mp (mem_filter.mp hz).1) hσ
  have h3 : ∀ᶠ a in L, ∑ z ∈ A, cellMass h i j D a.1 a.2 g V (Fintype.equivFin V) z σ ≤ ε / 2 := by
    refine Filter.Eventually.filter_mono hL (lattice_iff.mpr ?_)
    filter_upwards [hs, eventually_gt_atTop 0] with R hR hr
    filter_upwards [hR] with k hk
    refine (touching_le h hij D _ σ A (fun _ hz => (mem_filter.mp hz).2) hr hg k).trans ?_
    exact le_trans (le_of_eq (sum_congr (by ext x; rw [mem_filter, mem_filter]; rfl)
      (fun _ _ => rfl))) (hk V rfl (Fintype.equivFin V) σ hσ)
  have h4 := ge_of_tendsto h2 (.of_forall fun _ =>
    sum_nonneg fun _ _ => Duration.cellMass_nonneg h hij _ _ _ _ _ _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h4]
  exact (le_of_tendsto h2 h3).trans_lt (half_lt_self hε)

/-- The crowd condition of the soup is a consequence of the thin-slice estimate. -/
theorem crowd [NeBot L] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hm : m ≠ i) (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (hL : L ≤ lattice)
    (hc : Converges h i j D L M) (V : Type) [Fintype V] :
    Tendsto (fun g => ∑ z ∈ (Fintype.piFinset fun _ : V => cube D g) with
      ¬ Apart z, circle (M g V) z) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial V with hs | hn
  · have he (z : V → Cell) : Apart z := fun v w hvw => (hvw (Subsingleton.elim _ _)).elim
    simp [he]
  · have h1 := tendsto_finsetSum (cycles V) fun σ hσ =>
      touching_limit h hij hm hjm hf hL hc (wheel_one hσ).2
    rw [sum_const_zero] at h1
    exact h1.congr fun _ => sum_comm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State
end
