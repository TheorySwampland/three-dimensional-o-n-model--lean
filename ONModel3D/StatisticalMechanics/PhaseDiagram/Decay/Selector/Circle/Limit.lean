module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Low
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Square

/-! The finite inequalities in the boundary state: positivity of the words, the double labels
at all sites against the words with at most two of them, and the masses of the permutations
against the double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f : Fin n → Fin N → ℝ}

/-- The exchange on a dyadic torus is ferromagnetic. -/
theorem strength (h : Threshold.BoundaryState β ν) (k : ℕ) :
    ∀ _e : DyadicTorus k × Fin 3, (0 : ℝ) ≤ β := fun _ => h.pos.le

/-- The words of null directions on the dyadic tori. -/
def tour_pack (h : Threshold.BoundaryState β ν) (i j : Fin N) (k : ℕ) (f : Fin n → Fin N → ℝ)
    (x : Fin n → Site) (s D : Finset (Fin n)) : ℝ :=
  pack Prod.fst (torusTarget (dyadicProjection k)) (strength h k) i j
    (fun k l => skew i (f k) (f l)) (fun l => dyadicProjection k (x l)) s D

theorem tendsto_pack (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (f : Fin n → Fin N → ℝ)
    (x : Fin n → Site) (s D : Finset (Fin n)) : Tendsto (fun k => tour_pack h i j k f x s D) atTop
      (𝓝 (read ν (fun k => null i (f k)) x s D).re) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_turn h
    (continuous_looks (fun k => null i (f k)) x s D))
  refine h1.congr fun k => ?_
  rw [comp_apply, turn_word, mom_pack hij (strength h k) fun k l => null_dot i (f k) (f l),
    Complex.ofReal_re]
  rfl

theorem tour_pack_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (x : Fin n → Site)
    (s D : Finset (Fin n)) : 0 ≤ tour_pack h i j k f x s D :=
  wire_nonneg hij _ (fun _ _ => (skew_bounds (hf _) (hf _)).1) _ _

theorem read_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (x : Fin n → Site)
    (s D : Finset (Fin n)) : 0 ≤ (read ν (fun k => null i (f k)) x s D).re :=
  ge_of_tendsto (tendsto_pack h hij f x s D) (.of_forall fun k => tour_pack_nonneg h hij k hf x s D)

theorem word_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) {R : ℕ} (hd : 0 ≤ double i j ν R)
    (x : Fin n → Site) (s D : Finset (Fin n)) : 0 ≤ word i j ν R f x s D :=
  div_nonneg (read_nonneg h hij hf x s D) (by positivity)

/-- nullcone/diagram.md (3) in the boundary state. -/
theorem read_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (x : Fin n → Site) {c : Fin n → ℝ}
    (hc : ∀ k, 0 < c k) {a : ℕ} (ha : 1 ≤ a) (hn : n = 2 * a)
    (h0 : 0 < (read ν (fun k => null i (f k)) x Finset.univ ∅).re) :
    (∏ k, c k) * (read ν (fun k => null i (f k)) x Finset.univ Finset.univ).re /
        (read ν (fun k => null i (f k)) x Finset.univ ∅).re ≤
      ((∑ S ∈ Finset.univ.powersetCard 2, (∏ k ∈ S, c k) *
        (read ν (fun k => null i (f k)) x Finset.univ S).re) /
          (a * (read ν (fun k => null i (f k)) x Finset.univ ∅).re)) ^ a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ht (S : Finset (Fin n)) := tendsto_pack h hij f x Finset.univ S
  refine le_of_tendsto_of_tendsto (((ht Finset.univ).const_mul _).div (ht ∅) h0.ne')
    (((tendsto_finsetSum _ fun S _ => (ht S).const_mul (∏ k ∈ S, c k)).div
      ((ht ∅).const_mul (a : ℝ)) (mul_pos ha' h0).ne').pow a) ?_
  filter_upwards [(ht ∅).eventually (lt_mem_nhds h0)] with k hk
  exact pack_le hij (strength h k) hf _ hc ha (by rw [Fintype.card_fin, hn]) hk

/-- The mass of a permutation on a dyadic torus. -/
def load (h : Threshold.BoundaryState β ν) (i j : Fin N) (k : ℕ) (x : Fin n → Site)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  mass Prod.fst (torusTarget (dyadicProjection k)) (strength h k) i j
    (fun l => dyadicProjection k (x l)) σ

theorem load_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ) (x : Fin n → Site)
    (σ : Equiv.Perm (Fin n)) : 0 ≤ load h i j k x σ := mass_nonneg hij _ _ _

/-- The masses of the permutations against the double labels of null directions. -/
theorem load_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (x : Fin n → Site)
    (σ : Equiv.Perm (Fin n)) : (∏ v, skew i (f v) (f (σ v))) * load h i j k x σ ≤
      2 ^ n * tour_pack h i j k f x Finset.univ Finset.univ := by
  have h1 := pack_univ (u := Prod.fst) (v := torusTarget (dyadicProjection k)) hij (strength h k) (w := fun k => null i (f k))
    (fun k l => null_dot i (f k) (f l)) fun l => dyadicProjection k (x l)
  rw [mom_pairs hij (strength h k)] at h1
  simp only [null_dot] at h1
  have h2 (τ : Equiv.Perm (Fin n)) : 0 ≤ (1 / 2 : ℝ) ^ τ.cycleFactorsFinset.card *
      (∏ v, skew i (f v) (f (τ v))) * load h i j k x τ := mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun v _ => (skew_bounds (hf _) (hf _)).1)) (load_nonneg h hij k x τ)
  have h3 : ∑ τ : Equiv.Perm (Fin n), (1 / 2 : ℝ) ^ τ.cycleFactorsFinset.card *
      (∏ v, skew i (f v) (f (τ v))) * load h i j k x τ =
        tour_pack h i j k f x Finset.univ Finset.univ := by
    rw [← Complex.ofReal_inj]
    refine Eq.trans ?_ h1
    push_cast
    rfl
  have h4 := (Finset.single_le_sum (fun τ _ => h2 τ) (Finset.mem_univ σ)).trans_eq h3
  have hcard : σ.cycleFactorsFinset.card ≤ n := by
    have h5 := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 1) fun m hm =>
      one_le_two.trans (Equiv.Perm.two_le_of_mem_cycleType hm)
    rw [Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def, Multiset.card_map, smul_eq_mul,
      mul_one] at h5
    exact h5.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  have h6 : (1 : ℝ) ≤ 2 ^ n * (1 / 2) ^ σ.cycleFactorsFinset.card := by
    calc (1 : ℝ) = 2 ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard) (by positivity)
  have h7 : 0 ≤ (∏ v, skew i (f v) (f (σ v))) * load h i j k x σ := mul_nonneg
    (Finset.prod_nonneg fun v _ => (skew_bounds (hf _) (hf _)).1) (load_nonneg h hij k x σ)
  calc _ ≤ (2 ^ n * (1 / 2) ^ σ.cycleFactorsFinset.card) *
        ((∏ v, skew i (f v) (f (σ v))) * load h i j k x σ) := le_mul_of_one_le_left h7 h6
    _ = 2 ^ n * ((1 / 2) ^ σ.cycleFactorsFinset.card * (∏ v, skew i (f v) (f (σ v))) *
        load h i j k x σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
