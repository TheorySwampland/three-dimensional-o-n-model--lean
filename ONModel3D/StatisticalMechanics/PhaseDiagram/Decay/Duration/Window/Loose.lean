module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Point
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Planar

/-! A fixed set of directions controls all words of doubled labels on tables with separated
coordinate projections. The bound here may depend on the separation and on the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {n a R L : ℕ} {κ : ℝ} {f : Fin n → Fin N → ℝ} {x : Fin n → Site}

theorem loose_dist {L : ℝ} (hx : Loose κ L R x) (k l : Fin n) (hkl : k ≠ l) :
    κ * R ≤ dist (x k) (x l) := by
  refine (hx.2 k l hkl 0).trans ?_
  rw [dist_eq_norm, ← Int.cast_sub]
  exact norm_le_pi_norm (x k - x l) 0

theorem loose_snoc (hκ : κ ≤ 1) (hx : Loose κ L R x) :
    ∃ o : Site, Loose κ (↑(L + 1 : ℕ)) R (Fin.snoc x o : Fin (n + 1) → Site) := by
  let o : Site := fun _ => ((L + 1 : ℕ) : ℤ) * (R : ℤ)
  have ho (a : Fin 3) : (o a : ℝ) = ((L + 1 : ℕ) : ℝ) * R := by
    simp [o]
  have h1 (k : Fin n) (a : Fin 3) : κ * R ≤ |(o a : ℝ) - x k a| := by
    have h2 : |(x k a : ℝ)| ≤ ‖x k‖ := norm_le_pi_norm (x k) a
    have h3 := (le_abs_self _).trans (h2.trans (hx.1 k))
    rw [ho a]
    push_cast
    exact le_abs.mpr (.inl (by nlinarith [Nat.cast_nonneg (α := ℝ) R]))
  refine ⟨o, fun k => ?_, fun k l hkl a => ?_⟩
  · induction k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, pi_norm_le_iff_of_nonneg (by positivity)]
      intro a
      change |(o a : ℝ)| ≤ _
      rw [ho a, abs_of_nonneg (by positivity)]
    | cast k =>
      rw [Fin.snoc_castSucc]
      exact (hx.1 k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ L)
        (Nat.cast_nonneg _))
  · induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl hkl
      | cast l =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact h1 l a
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last, abs_sub_comm]
        exact h1 k a
      | cast l =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hx.2 k l (fun h => hkl (by rw [h])) a

theorem ratio_cap {C c w t T : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (hl : c ≤ w)
    (hu : w ≤ C) (ht : 0 ≤ t) (ht' : t ≤ T) :
    w * (t / (a * w)) ^ a ≤ C * (T / (a * c)) ^ a := by
  have hw := hc.trans_le hl
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact mul_le_mul hu (pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (ht.trans ht') ht' (by positivity) (mul_le_mul_of_nonneg_left hl ha'.le)) a)
    (by positivity) (hw.le.trans hu)

theorem loose_word_even (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hb : Chain.Bounded i j ν) (hL : Low i j ν) (ha : 1 ≤ a) (hn : n = 2 * a)
    (hf : ∀ l, ∑ t ∈ univ.erase i, f l t ^ 2 = 1)
    (hp : ∀ k l, k ≠ l → 0 < skew i (f k) (f l)) (hκ : 0 < κ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Loose κ L R x →
      Circle.word i j ν R f x univ univ ≤ C := by
  have hu (l) := (hf l).le
  obtain ⟨c, hc, hfloor⟩ := hL.floor n f κ L ⟨a, by omega⟩ hκ hu hp
  obtain ⟨M, hM, htop⟩ := word_bound h hij hb n κ L hκ
  let S := (univ : Finset (Fin n)).powersetCard 2
  refine ⟨M * (S.card * M / (a * c)) ^ a, by positivity, ?_⟩
  filter_upwards [hfloor, htop] with R h1 h2 x hx
  have hc' := h1 x hx
  have h3 (D : Finset (Fin n)) (hd : D.card ≤ 2) : Circle.word i j ν R f x univ D ≤ M :=
    h2 f x _ _ hu (fun l _ => hf l) (subset_univ _) hd (fun l _ => hx.1 l)
      (fun k _ l _ => loose_dist hx k l)
  have hd := ((Growth.profile h hij).double_pos R).le
  refine (word_ratio h hij hu R x ha hn (hc.trans_le hc')).trans
    (ratio_cap ha hc hc' (h3 ∅ (by simp))
      (sum_nonneg fun _ _ => word_nonneg h hij hu hd _ _ _) ?_)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ M fun D hD => h3 D (mem_powersetCard.mp hD).2.le

theorem loose_word_aux (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hb : Chain.Bounded i j ν) (hL : Low i j ν) (ha : 1 ≤ a) (hn : n = 2 * a)
    {o : Fin n} {g : Fin N → ℝ} (hfo : f o = 0)
    (hf : ∀ l, l ≠ o → ∑ t ∈ univ.erase i, f l t ^ 2 = 1)
    (hp : ∀ k l, k ≠ l → 0 < skew i (f k) (f l))
    (hg : ∑ t ∈ univ.erase i, g t ^ 2 = 1) (hgf : ∀ l, 1 ≤ skew i g (f l))
    (hκ : 0 < κ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Loose κ L R x →
      Circle.word i j ν R f x (others o) (others o) ≤ C := by
  have hu (l) : ∑ t ∈ univ.erase i, f l t ^ 2 ≤ 1 := by
    by_cases hl : l = o
    · simp [hl, hfo]
    · exact (hf l hl).le
  have hu' (l) : ∑ t ∈ univ.erase i, Function.update f o g l t ^ 2 = 1 := by
    by_cases hl : l = o
    · rwa [hl, Function.update_self]
    · rw [Function.update_of_ne hl]; exact hf l hl
  obtain ⟨c, hc, hfloor⟩ := hL.floor n f κ L ⟨a, by omega⟩ hκ hu hp
  obtain ⟨M, hM, htop⟩ := word_bound h hij hb n κ L hκ
  let S := (others o).powersetCard 2
  let T : ℝ := S.card * M + (others o).card * (M + M)
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨N * (M * (T / (a * c)) ^ a), by positivity, ?_⟩
  filter_upwards [hfloor, htop, (tendsto_double h hij).eventually_le_const one_pos]
    with R h1 h2 hd' x hx
  have hc' := h1 x hx
  have hd := ((Growth.profile h hij).double_pos R).le
  have h3 (s D : Finset (Fin n)) (hDs : D ⊆ s) (hs : D ⊆ others o) (hd : D.card ≤ 2) :
      Circle.word i j ν R f x s D ≤ M :=
    h2 f x _ _ hu (fun l hl => hf l (ne_of_mem_erase (hs hl))) hDs hd (fun l _ => hx.1 l)
      (fun k _ l _ => loose_dist hx k l)
  have h4 (v) : Circle.word i j ν R (Function.update f o g) x univ {o, v} ≤ M :=
    h2 _ _ _ _ (fun l => (hu' l).le) (fun l _ => hu' l) (subset_univ _) card_le_two
      (fun l _ => hx.1 l) (fun k _ l _ => loose_dist hx k l)
  refine (word_ratio_odd h hij hu hfo hg one_pos hgf R x ha hn (hc.trans_le hc')).trans
    (mul_le_mul_of_nonneg_left (ratio_cap ha hc hc'
      (h3 _ ∅ (empty_subset _) (empty_subset _) (by simp)) ?_ ?_) (Nat.cast_nonneg _))
  · exact add_nonneg (sum_nonneg fun _ _ => word_nonneg h hij hu hd _ _ _)
      (sum_nonneg fun _ _ => add_nonneg (word_nonneg h hij hu hd _ _ _)
        (mul_nonneg (by positivity) (word_nonneg h hij (fun t => (hu' t).le) hd _ _ _)))
  · unfold T
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    refine add_le_add (sum_le_card_nsmul _ _ M fun D hD =>
      h3 _ D (subset_univ _) (mem_powersetCard.mp hD).1 (mem_powersetCard.mp hD).2.le)
      (sum_le_card_nsmul _ _ _ fun v hv => ?_)
    refine add_le_add (h3 _ _ (singleton_subset_iff.mpr hv) (singleton_subset_iff.mpr hv)
      (by simp)) ?_
    rw [one_pow, inv_one, one_mul]
    exact (mul_le_mul_of_nonneg_left (h4 v) hd).trans (mul_le_of_le_one_left hM.le hd')

theorem loose_word (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hb : Chain.Bounded i j ν) (hL : Low i j ν) {g : Fin N → ℝ}
    (hf : ∀ l, ∑ t ∈ univ.erase i, f l t ^ 2 = 1)
    (hp : ∀ k l, k ≠ l → 0 < skew i (f k) (f l))
    (hg : ∑ t ∈ univ.erase i, g t ^ 2 = 1) (hgf : ∀ l, 1 ≤ skew i g (f l))
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Loose κ L R x →
      Circle.word i j ν R f x univ univ ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_le_one, .of_forall fun R x _ => ?_⟩
    rw [univ_eq_empty, word_empty]
  rcases Nat.even_or_odd' n with ⟨a, ha | ha⟩
  · exact loose_word_even h hij hb hL (by omega) ha hf hp hκ L
  let F : Fin (n + 1) → Fin N → ℝ := Fin.snoc f 0
  have h1 (k) : F (Fin.castSucc k) = f k := by simp [F]
  have h2 : F (Fin.last n) = 0 := by simp [F]
  have h3 (l) (hl : l ≠ Fin.last n) : ∑ t ∈ univ.erase i, F l t ^ 2 = 1 := by
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
    rw [h1]
    exact hf k
  have h4 (k l) (hkl : k ≠ l) : 0 < skew i (F k) (F l) := by
    induction k using Fin.lastCases with
    | last => simp [h2, skew]
    | cast k =>
      induction l using Fin.lastCases with
      | last => simp [h2, skew]
      | cast l => rw [h1, h1]; exact hp _ _ (fun e => hkl (by rw [e]))
  have h5 (l) : 1 ≤ skew i g (F l) := by
    induction l using Fin.lastCases with
    | last => simp [h2, skew]
    | cast l => rw [h1]; exact hgf l
  obtain ⟨C, hc, ht⟩ := loose_word_aux h hij hb hL (a := a + 1) (by omega) (by omega)
    h2 h3 h4 hg h5 hκ (L + 1)
  refine ⟨C, hc, ?_⟩
  filter_upwards [ht] with R hR x hx
  obtain ⟨o, ho⟩ := loose_snoc hκ' hx
  have he := word_first i j ν R F (Fin.snoc x o)
  simp only [h1, Fin.snoc_castSucc] at he
  rw [he]
  exact hR _ ho

/-- Domination on all tables with separated coordinate projections. -/
theorem loose_density {m : Fin N} (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hm : m ≠ i) (hjm : j ≠ m) (hb : Chain.Bounded i j ν) (hL : Low i j ν)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (L : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : ∀ v, σ v ≠ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Loose κ L R x →
      density h i j R x σ ≤ C := by
  obtain ⟨f, g, hf, hg, hgf, hp⟩ := fixed_directions hij hm hjm n
  obtain ⟨A, hA, hd⟩ := density_le_fixed h hij hf hp σ hσ
  obtain ⟨B, hB, hw⟩ := loose_word h hij hb hL hf hp hg hgf hκ hκ' L
  exact ⟨A * B, mul_nonneg hA.le hB, hw.mono fun R hR x hx =>
    (hd R x).trans (mul_le_mul_of_nonneg_left (hR x hx) hA.le)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
