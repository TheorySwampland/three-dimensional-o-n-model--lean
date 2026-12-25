module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Press
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Total

/-! The chains through all marks in all orders, uniformly in the place of the label and in the
outer potentials, for thin and well separated tubes, the second formula of lemma four of
decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open MeasureTheory Filter
open Mass (Space chain slab sides shuffle sided Tower Nested)
open scoped Classical ENNReal Topology

variable {V ι : Type} [LinearOrder ι]

/-- The scales grow so fast that every tube is short for the previous one. -/
def Spaced (h : ℕ) (q : ι → ℕ) : Prop := ∀ i j, i < j → 2 * q i + h + 3 ≤ q j

/-- The point stays away from the ends of the tubes. -/
def Deep (h g : ℕ) (q : ι → ℕ) (x₀ : Cell) (y : Space) : Prop := ∀ i, y ∈ stick g (q i) x₀ ∧
  corner g (q i) x₀ 2 + (1 / 2) ^ h * length (q i) ≤ y 2 ∧
  y 2 + (1 / 2) ^ h * length (q i) ≤ corner g (q i) x₀ 2 + length (q i)

/-- A label with its tubes and its outer potentials, which vary little in the tubes. -/
structure Label (ι : Type) [LinearOrder ι] (h : ℕ) where
  g : ℕ
  q : ι → ℕ
  x₀ : Cell
  y : Space
  F : Space → ℝ≥0∞
  F' : Space → ℝ≥0∞
  a : ℕ
  ω : ℝ
  fine : ∀ i, 2 * q i ≤ g
  spaced : Spaced h q
  deep : Deep h g q x₀ y
  a_le : 1 ≤ a ∧ ∀ i, a ≤ q i
  ω_mem : 0 ≤ ω ∧ ω ≤ 1
  finite : F y ≠ 0 ∧ F y ≠ ∞ ∧ F' y ≠ 0 ∧ F' y ≠ ∞
  measurable : Measurable F ∧ Measurable F'
  flat : ∀ i, ∀ u ∈ stick g (q i) x₀, F y * ENNReal.ofReal (1 - ω) ≤ F u ∧
    F u ≤ F y * ENNReal.ofReal (1 + ω)
  flat' : ∀ i, ∀ u ∈ stick g (q i) x₀, F' y * ENNReal.ofReal (1 - ω) ≤ F' u ∧
    F' u ≤ F' y * ENNReal.ofReal (1 + ω)

variable {h : ℕ}

theorem log_shape (q : ℕ) : Real.log (length q / width q) = q * Real.log 2 := by
  have h1 : length q / width q = 2 ^ q := by
    rw [length, width, two_mul, pow_add, one_div, inv_pow]
    field_simp
  rw [h1, Real.log_pow]

theorem Label.tower (t : Label ι h) : Tower (fun i => corner t.g (t.q i) t.x₀) (fun i => width (t.q i))
    (fun i => length (t.q i)) t.y ((1 / 2) ^ h) where
  width i := width_pos _
  shape i := by
    have h1 : (1 / 2 : ℝ) ^ (2 * t.q i) ≤ (1 / 2) ^ (t.q i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := t.a_le.2 i; have := t.a_le.1; omega)
    rw [pow_succ] at h1
    rw [width, length]
    linarith
  margin := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  center i := (t.deep i).1
  low i := (t.deep i).2.1
  high i := (t.deep i).2.2
  nested i j hij u hu := by
    obtain ⟨x, hx, hr⟩ := exists_room (t.fine j) hu
    refine room_stick (t.fine i) (tube_mono ?_ hx) hr
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have := t.spaced i j hij; omega
  short i j hij := by
    have h1 := t.spaced i j hij
    have h2 : (1 / 2 : ℝ) ^ t.q j ≤ (1 / 2) ^ (2 * t.q i + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (1 / 2 : ℝ) ^ t.q j ≤ (1 / 2) ^ (h + t.q i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (0 : ℝ) < (1 / 2) ^ (2 * t.q i) := by positivity
    have h5 : (0 : ℝ) < (1 / 2) ^ (h + t.q i) := by positivity
    rw [pow_add] at h2
    rw [pow_succ] at h3
    simp only [width, length]
    refine ⟨by linarith, ?_⟩
    rw [← pow_add]
    linarith

theorem Label.nest (t : Label ι h) (n : ℕ) : Nested volume (core_kernel t.g t.q t.x₀)
    (fun i => stick t.g (t.q i) t.x₀) (Mass.core (fun i => corner t.g (t.q i) t.x₀)
      (fun i => width (t.q i)) (fun i => length (t.q i)) ((1 / 2) ^ h) n)
    (fun i => Metric.closedBall t.y (width (t.q i)))
    (ENNReal.ofReal (Mass.fault ((1 / 2) ^ h) n (t.a * Real.log 2))) n := by
  have h1 : (0 : ℝ) < t.a := by exact_mod_cast t.a_le.1
  refine t.tower.nest (mul_pos h1 (Real.log_pos one_lt_two)) (fun i => ?_) n
  rw [log_shape]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast t.a_le.2 i) (Real.log_pos one_lt_two).le

/-- The normalized potential, cut off outside the tubes. -/
def cut (F : Space → ℝ≥0∞) (y : Space) (ω : ℝ) (u : Space) : ℝ≥0∞ :=
  min (F u / F y) (ENNReal.ofReal (1 + ω))

omit [LinearOrder ι] in
theorem chain_congr {g : ℕ} {q : ι → ℕ} {x₀ : Cell} {F F' : Space → ℝ≥0∞}
    (hF : ∀ i, ∀ u ∈ stick g (q i) x₀, F u = F' u) (l : List ι) {y : Space} (hy : F y = F' y) :
    chain volume (core_kernel g q x₀) l F y = chain volume (core_kernel g q x₀) l F' y := by
  induction l generalizing y with
  | nil => exact hy
  | cons i l ih =>
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ stick g (q i) x₀
    · rw [ih (hF i u hu)]
    · rw [core_eq, Set.indicator_of_notMem hu, zero_mul, zero_mul]

theorem cut_mul {F : Space → ℝ≥0∞} {y u : Space} {ω : ℝ} (h0 : F y ≠ 0) (h1 : F y ≠ ∞)
    (hu : F u ≤ F y * ENNReal.ofReal (1 + ω)) : F u = cut F y ω u * F y := by
  rw [cut, min_eq_left (ENNReal.div_le_of_le_mul' hu), ENNReal.div_mul_cancel h0 h1]

theorem shuffle_cut (t : Label ι h) {F : Space → ℝ≥0∞} (hF : Measurable F) (h0 : F t.y ≠ 0)
    (h1 : F t.y ≠ ∞) (hf : ∀ i, ∀ u ∈ stick t.g (t.q i) t.x₀, F u ≤ F t.y * ENNReal.ofReal (1 + t.ω))
    (s : V → ι) (A : Finset V) : shuffle volume (core_kernel t.g t.q t.x₀) s A F t.y =
      shuffle volume (core_kernel t.g t.q t.x₀) s A (cut F t.y t.ω) t.y * F t.y := by
  have hm : Measurable (cut F t.y t.ω) := (hF.div_const _).min measurable_const
  have h2 : F t.y ≤ F t.y * ENNReal.ofReal (1 + t.ω) := le_mul_of_one_le_right' (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [t.ω_mem.1]))
  rw [shuffle, shuffle, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← chain_mul hm]
  exact chain_congr (fun i u hu => cut_mul h0 h1 (hf i u hu)) _ (cut_mul h0 h1 h2)

/-- The chains on both sides of the label. -/
def total (t : Label ι h) (s : V → ι) (S : Finset V) : ℝ≥0∞ := ∑ A ∈ S.powerset,
  shuffle volume (core_kernel t.g t.q t.x₀) s A t.F t.y *
    shuffle volume (core_kernel t.g t.q t.x₀) s (S \ A) t.F' t.y

/-- Thin tubes and flat potentials. -/
def thin : Filter (Label ι h) := comap (fun t => (t.a, t.ω)) (atTop ×ˢ 𝓝 0)

theorem fault_tendsto (θ : ℝ) (n : ℕ) : Tendsto (fun t : Label ι h => ENNReal.ofReal
    (Mass.fault θ n (t.a * Real.log 2))) thin (𝓝 0) := by
  have h1 : Tendsto (fun a : ℕ => Mass.fault θ n (a * Real.log 2)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)) _
  have h2 : Tendsto (fun t : Label ι h => t.a) thin atTop := tendsto_fst.comp tendsto_comap
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (h1.comp h2)

theorem total_tendsto (s : V → ι) (S : Finset V) : Tendsto (fun t : Label ι h =>
    total t s S / (t.F t.y * t.F' t.y)) thin (𝓝 (sided s S)) := by
  have hω : Tendsto (fun t : Label ι h => t.ω) thin (𝓝 0) := tendsto_snd.comp tendsto_comap
  have hlow : Tendsto (fun t : Label ι h => ENNReal.ofReal (1 - t.ω)) thin (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hω)
  have hhigh : Tendsto (fun t : Label ι h => ENNReal.ofReal (1 + t.ω)) thin (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal (by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hω)
  have hdeep (t : Label ι h) (j : ℕ) (hj : j ≤ S.card) (i : ι) : t.y ∈ Mass.core
      (fun i => corner t.g (t.q i) t.x₀) (fun i => width (t.q i)) (fun i => length (t.q i))
        ((1 / 2) ^ h) S.card j i := by
    have h1 := t.deep i
    have h2 := Mass.room_le (θ := (1 / 2) ^ h) (by positivity) hj
    have h3 := mul_le_mul_of_nonneg_right h2 (length_pos (t.q i)).le
    have h4 : 0 < (1 / 2 : ℝ) ^ h * length (t.q i) := mul_pos (by positivity) (length_pos _)
    exact ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  have hval {F : Space → ℝ≥0∞} {y : Space} {ω : ℝ} (hω : 0 ≤ ω) (h0 : F y ≠ 0) (h1 : F y ≠ ∞)
      {u : Space} (hu : F y * ENNReal.ofReal (1 - ω) ≤ F u) : ENNReal.ofReal (1 - ω) ≤ cut F y ω u :=
    le_min ((ENNReal.le_div_iff_mul_le (.inl h0) (.inl h1)).mpr (by rwa [mul_comm]))
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hself (F : Space → ℝ≥0∞) (y : Space) {ω : ℝ} (hω : 0 ≤ ω) :
      F y * ENNReal.ofReal (1 - ω) ≤ F y := mul_le_of_le_one_right' (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have h1 := Mass.total_tendsto (L := thin) (T := Label ι h) (μ := volume) (s := s) (n := S.card)
    (fun t => t.nest S.card) (fun t j i => Set.inter_subset_left) hdeep (fault_tendsto _ _)
    ENNReal.one_ne_top ENNReal.one_ne_top hlow hhigh
    (F := fun t => cut t.F t.y t.ω) (fun t => hval t.ω_mem.1 t.finite.1 t.finite.2.1 (hself _ _ t.ω_mem.1))
    (fun t i u hu => hval t.ω_mem.1 t.finite.1 t.finite.2.1 (t.flat i u hu).1)
    (fun t u => min_le_right _ _) hlow hhigh
    (F' := fun t => cut t.F' t.y t.ω)
    (fun t => hval t.ω_mem.1 t.finite.2.2.1 t.finite.2.2.2 (hself _ _ t.ω_mem.1))
    (fun t i u hu => hval t.ω_mem.1 t.finite.2.2.1 t.finite.2.2.2 (t.flat' i u hu).1)
    (fun t u => min_le_right _ _) (S := S) le_rfl
  rw [mul_one, mul_one] at h1
  refine h1.congr fun t => ?_
  have h2 : t.F t.y * t.F' t.y ≠ 0 := mul_ne_zero t.finite.1 t.finite.2.2.1
  have h3 : t.F t.y * t.F' t.y ≠ ∞ := ENNReal.mul_ne_top t.finite.2.1 t.finite.2.2.2
  rw [ENNReal.eq_div_iff h2 h3, total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [shuffle_cut t t.measurable.1 t.finite.1 t.finite.2.1 (fun i u hu => (t.flat i u hu).2),
    shuffle_cut t t.measurable.2 t.finite.2.2.1 t.finite.2.2.2 (fun i u hu => (t.flat' i u hu).2)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
