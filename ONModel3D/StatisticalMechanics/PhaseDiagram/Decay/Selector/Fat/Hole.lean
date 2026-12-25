module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Bump

/-! The part of a tube where no window of an allowed cell is one has small Newton potential,
uniformly in the tube, the point and the excluded cells, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space slab sides)
open Tube (gap)
open scoped Classical ENNReal Topology

variable {g q : ℕ} {x x' : Cell} {y : Space} {E : Finset Cell}

/-- The width and the length of a tube. -/
def width (q : ℕ) : ℝ := (1 / 2) ^ (2 * q)

def length (q : ℕ) : ℝ := (1 / 2) ^ q

theorem width_pos (q : ℕ) : 0 < width q := by rw [width]; positivity

theorem length_pos (q : ℕ) : 0 < length q := by rw [length]; positivity

/-- The corner of a tube. -/
def corner (g q : ℕ) (x : Cell) (k : Fin 3) : ℝ := side g * (x k / extent g q k * extent g q k : ℤ)

/-- The tube as a set of points. -/
def stick (g q : ℕ) (x : Cell) : Set Space := slab (corner g q x) (sides (width q) (length q))

theorem extent_side (h : 2 * q ≤ g) (k : Fin 3) :
    side g * extent g q k = sides (width q) (length q) k := by
  have h1 (a : ℕ) (ha : a ≤ g) : side g * ((2 ^ (g - a) : ℕ) : ℝ) = (1 / 2) ^ a := by
    have : (1 / 2 : ℝ) ^ g = (1 / 2) ^ a * (1 / 2) ^ (g - a) := by rw [← pow_add]; congr 1; omega
    rw [side, this, Nat.cast_pow, mul_assoc, ← mul_pow]
    norm_num
  fin_cases k
  · exact h1 (2 * q) h
  · exact h1 (2 * q) h
  · exact h1 q (by omega)

theorem room_stick (h : 2 * q ≤ g) (hx : x' ∈ tube g q x) : room g x' ⊆ stick g q x := fun y hy k => by
  have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hx k)
  have h2 : side g * x' k ≤ y k ∧ y k ≤ side g * x' k + side g := hy k
  have h3 := extent_side h k
  have hs := side_pos g
  have h4 : ((x k / extent g q k * extent g q k : ℤ) : ℝ) ≤ x' k := by exact_mod_cast h1.1
  have h5 : (x' k : ℝ) + 1 ≤ (x k / extent g q k * extent g q k : ℤ) + extent g q k := by
    exact_mod_cast h1.2
  have h6 := mul_le_mul_of_nonneg_left h4 hs.le
  have h7 := mul_le_mul_of_nonneg_left h5 hs.le
  rw [← h3, corner]
  constructor
  · linarith [h2.1]
  · linarith [h2.2]

/-- The closed cells cover the closed tube. -/
theorem exists_room (h : 2 * q ≤ g) (hy : y ∈ stick g q x) : ∃ x' ∈ tube g q x, y ∈ room g x' := by
  have hs := side_pos g
  set lo : Fin 3 → ℤ := fun k => x k / extent g q k * extent g q k with hlo
  have h1 (k : Fin 3) : (lo k : ℝ) ≤ 2 ^ g * y k ∧ 2 ^ g * y k ≤ lo k + extent g q k := by
    have h2 := hy k
    rw [← extent_side h k, corner, ← scale_mul g (y k), Set.mem_Icc, ← mul_add] at h2
    exact ⟨le_of_mul_le_mul_left h2.1 hs, le_of_mul_le_mul_left h2.2 hs⟩
  refine ⟨fun k => min ⌊2 ^ g * y k⌋ (lo k + extent g q k - 1), ?_, fun k => ?_⟩
  · refine Fintype.mem_piFinset.mpr fun k => mem_Ico.mpr ⟨le_min ?_ ?_, ?_⟩
    · exact Int.le_floor.mpr (h1 k).1
    · have : (1 : ℤ) ≤ extent g q k := by exact_mod_cast extent_pos g q k
      linarith
    · exact (min_le_right _ _).trans_lt (by linarith)
  · have h2 : ((min ⌊2 ^ g * y k⌋ (lo k + extent g q k - 1) : ℤ) : ℝ) ≤ 2 ^ g * y k :=
      le_trans (by exact_mod_cast min_le_left _ _) (Int.floor_le _)
    have h3 : 2 ^ g * y k ≤ ((min ⌊2 ^ g * y k⌋ (lo k + extent g q k - 1) : ℤ) : ℝ) + 1 := by
      rcases min_cases ⌊2 ^ g * y k⌋ (lo k + extent g q k - 1) with ⟨h4, _⟩ | ⟨h4, _⟩
      · rw [h4]; exact (Int.lt_floor_add_one _).le
      · rw [h4]; push_cast; linarith [(h1 k).2]
    have h4 := mul_le_mul_of_nonneg_left h2 hs.le
    have h5 := mul_le_mul_of_nonneg_left h3 hs.le
    rw [scale_mul] at h4 h5
    exact ⟨h4, h5.trans_eq (by ring)⟩

/-- The cells which do not touch the given ones. -/
def clear (E : Finset Cell) (x : Cell) : Prop := ∀ x' ∈ E, 2 ≤ gap x x'

/-- The part of a tube which the allowed windows miss. -/
def hole (g q : ℕ) (x : Cell) (E : Finset Cell) : Set Space :=
  {y ∈ stick g q x | ∀ x' ∈ tube g q x, clear E x' → bump g x' y ≠ 1}

theorem hole_subset (h : 2 * q ≤ g) : hole g q x E ⊆ (⋃ x' ∈ tube g q x, wall g x') ∪
    ⋃ x' ∈ (tube g q x).filter fun x' => ¬ clear E x', room g x' := by
  rintro y ⟨hy, hn⟩
  obtain ⟨x', hx, hr⟩ := exists_room h hy
  by_cases hw : y ∈ wall g x'
  · exact .inl (Set.mem_iUnion₂.mpr ⟨x', hx, hw⟩)
  · by_cases hc : clear E x'
    · exact absurd (bump_one hr hw) (hn x' hx hc)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨x', mem_filter.mpr ⟨hx, hc⟩, hr⟩)

theorem card_tube (g q : ℕ) (x : Cell) :
    (tube g q x).card = extent g q 0 * extent g q 1 * extent g q 2 := by
  rw [tube, Fintype.card_piFinset, Fin.prod_univ_three]
  simp [tile]

/-- Few cells touch a given one. -/
theorem card_touch (T : Finset Cell) (E : Finset Cell) :
    (T.filter fun x => ¬ clear E x).card ≤ E.card * 27 := by
  have h1 : (T.filter fun x => ¬ clear E x) ⊆
      E.biUnion fun x' => Fintype.piFinset fun k => Icc (x' k - 1) (x' k + 1) := fun x hx => by
    obtain ⟨_, hn⟩ := mem_filter.mp hx
    rw [clear] at hn
    push Not at hn
    obtain ⟨x', hx', h⟩ := hn
    refine mem_biUnion.mpr ⟨x', hx', Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr ?_⟩
    have := natAbs_le_gap x x' k
    omega
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ 27 fun x' _ => ?_))
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  simp [Int.card_Icc]
  ring_nf
  norm_num

theorem volume_hole (h : 2 * q ≤ g) :
    volume (hole g q x E) ≤ ENNReal.ofReal ((2 + 27 * E.card) * side g) := by
  have hs := side_pos g
  have hs1 : side g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : ((tube g q x).card : ℝ) * side g ^ 3 ≤ 1 := by
    rw [card_tube]
    push_cast
    calc _ = (side g * extent g q 0) * (side g * extent g q 1) * (side g * extent g q 2) := by ring
      _ ≤ 1 * 1 * 1 := by
        rw [extent_side h, extent_side h, extent_side h]
        have h2 : width q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h3 : length q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h4 := (width_pos q).le
        have h5 := (length_pos q).le
        exact mul_le_mul (mul_le_mul h2 h2 h4 zero_le_one) h3 h5 (by norm_num)
      _ = 1 := by norm_num
  have h2 : (2 : ℝ) / 2 ^ (g + 3) = side g / 4 := by
    rw [side, one_div, inv_pow, pow_add]; field_simp; norm_num
  refine (measure_mono (hole_subset h)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun x' _ => volume_wall g x'))
    ((measure_biUnion_finset_le _ _).trans_eq (sum_congr rfl fun x' _ => volume_room g x'))).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (((tube g q x).filter fun x' => ¬ clear E x').card : ℝ) ≤ E.card * 27 := by
    exact_mod_cast card_touch _ _
  have h4 : side g ^ 3 ≤ side g := pow_le_of_le_one hs.le hs1 (by norm_num)
  rw [h2]
  calc _ = ((tube g q x).card * side g ^ 3) * (6 * (side g / 4)) +
        (((tube g q x).filter fun x' => ¬ clear E x').card : ℝ) * side g ^ 3 := by ring
    _ ≤ 1 * (6 * (side g / 4)) + E.card * 27 * side g := by gcongr
    _ ≤ _ := by nlinarith

/-- The Newton potential of a set. -/
theorem newton_le (A : Set Space) {r : ℝ} (hr : 0 < r) (y : Space) :
    ∫⁻ u in A, ENNReal.ofReal (‖y - u‖⁻¹) ≤
      ENNReal.ofReal r⁻¹ * volume A + ENNReal.ofReal (208 * r ^ 2) := by
  let B : Set Space := slab (fun k => y k - r) (sides (2 * r) (2 * r))
  have hB : MeasurableSet B := Mass.measurableSet_slab _ _
  have h1 (u : Space) : ENNReal.ofReal (‖y - u‖⁻¹) ≤ ENNReal.ofReal r⁻¹ +
      B.indicator (fun u => ENNReal.ofReal (‖y - u‖⁻¹)) u := by
    by_cases hu : u ∈ B
    · rw [Set.indicator_of_mem hu]; exact le_add_self
    · refine le_add_right (ENNReal.ofReal_le_ofReal (inv_anti₀ hr ?_))
      by_contra hn
      refine hu fun k => ?_
      have h2 := (Mass.coord_le (y - u) k).trans (not_le.mp hn).le
      rw [PiLp.sub_apply, abs_le] at h2
      have h3 : sides (2 * r) (2 * r) k = 2 * r := by fin_cases k <;> rfl
      rw [h3]
      exact ⟨by linarith, by linarith⟩
  refine (lintegral_mono fun u => h1 u).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
  refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_indicator hB]
  refine (Mass.mass_le (by positivity) (by positivity) _ y).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_self (by positivity)]
  have : Real.log (1 + 1) ≤ 1 := by norm_num; linarith [Real.log_two_lt_d9]
  nlinarith [sq_nonneg r]

/-- The missed part has small potential. -/
theorem hole_small (n : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ g in atTop, ∀ q, 2 * q ≤ g → ∀ x (E : Finset Cell),
    E.card ≤ n → ∀ y : Space, ∫⁻ u in hole g q x E, ENNReal.ofReal (‖y - u‖⁻¹) ≤ ENNReal.ofReal η := by
  let r := √(η / 416)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = η / 416 := Real.sq_sqrt (by positivity)
  have h1 : Tendsto (fun g => r⁻¹ * ((2 + 27 * n) * side g)) atTop (𝓝 (r⁻¹ * ((2 + 27 * n) * 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_mul _
  rw [mul_zero, mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds (half_pos hη))] with g hg q hq x E hE y
  refine (newton_le _ hr y).trans ?_
  refine (add_le_add_left (mul_le_mul_right (volume_hole hq) _) _).trans ?_
  have hs := side_pos g
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : r⁻¹ * ((2 + 27 * E.card) * side g) ≤ r⁻¹ * ((2 + 27 * n) * side g) := by
    have : (E.card : ℝ) ≤ n := by exact_mod_cast hE
    gcongr
  rw [hr2]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
