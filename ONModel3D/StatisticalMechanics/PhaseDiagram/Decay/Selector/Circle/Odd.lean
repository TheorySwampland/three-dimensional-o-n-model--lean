module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Extra
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign

/-! The explicit bound at points for an odd number of marks, with one auxiliary label of the
direction `e i` at a further point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum)
open Duration (unit windowed_unit two_unit)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f : Fin n → Fin N → ℝ} {g : Fin N → ℝ} {p : Fin n → Space} {o : Fin n} {a : ℕ} {b c : ℝ}

/-- The amplitude of the second charge tends to zero. -/
theorem tendsto_double (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Tendsto (double i j ν) atTop (𝓝 0) := by
  have h1 (R : ℕ) : double i j ν R ≤ √2 * axial i j ν R := by
    have ha := ((Growth.profile h hij).pos R).le
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Growth.double_sq h hij, mul_pow, Real.sq_sqrt zero_le_two]
    have h2 := Graph.State.deficit_nonneg h hij (unit 0) (Duration.unit_nonneg (axis R))
      (Duration.unit_nonneg (axis R))
    have h3 : Duration.windowed i j ν {unit 0, unit 0} {unit (axis R), unit (axis R)} =
        charge i j 2 ν (axis R) := by
      have h4 := windowed_unit i j ν {0, 0} {axis R, axis R}
      rw [Growth.table_double h.stationary, sub_zero] at h4
      simpa using h4
    have h5 : Graph.State.two i j ν (unit 0) (unit (axis R)) = axial i j ν R := by
      have h6 := two_unit (i := i) (j := j) h 0 (axis R)
      rw [sub_zero] at h6
      exact h6
    rw [Graph.State.deficit, h3, h5] at h2
    linarith
  have h2 (R : ℕ) : axial i j ν R ≤ 2 / N * (375 / (1 + R)) := by
    have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
    have h3 : axial i j ν R = 2 / N * spinTwoPoint ν (axis R) :=
      Growth.charge_one h.stationary h.isotropic _
    rw [h3]
    refine mul_le_mul_of_nonneg_left ((h.point _).2.trans_eq ?_) (by positivity)
    have h4 : dist (axis R) 0 = (R : ℝ) := by
      have h5 : axis R = Pi.single 0 (R : ℤ) := by
        funext k
        fin_cases k <;> rfl
      rw [dist_zero_right, h5, Pi.norm_single]
      simp
    rw [h4]
  have h3 : Tendsto (fun R : ℕ => √2 * (2 / N * (375 / (1 + (R : ℝ))))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun R : ℕ => 375 / (1 + (R : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    simpa using (h4.const_mul (2 / (N : ℝ))).const_mul √2
  exact squeeze_zero (fun R => ((Growth.profile h hij).double_pos R).le)
    (fun R => (h1 R).trans (mul_le_mul_of_nonneg_left (h2 R) (Real.sqrt_nonneg 2))) h3

/-- The sum over the pairs of doubled marks and over the single marks. -/
def twiceOdd (b : ℝ) (W : Fin n → Fin n → ℝ) (o : Fin n) : ℝ :=
  b ^ 2 / 2 * ∑ S ∈ (others o).powersetCard 2, seatSum W Finset.univ S +
    b / 2 * ∑ v ∈ others o, seatSum W (others o) {v}

/-- The bound for the double labels at `2 * a - 1` points with the auxiliary point `o`. -/
def psiOdd (b : ℝ) (a : ℕ) (W : Fin n → Fin n → ℝ) (o : Fin n) : ℝ :=
  pairSum W Finset.univ * (twiceOdd b W o / (a * pairSum W Finset.univ)) ^ a

/-- Two-element sets with and without `o`. -/
theorem sum_pairs (o : Fin n) (F : Finset (Fin n) → ℝ) : ∑ S ∈ Finset.univ.powersetCard 2, F S =
    ∑ S ∈ (others o).powersetCard 2, F S + ∑ v ∈ others o, F {o, v} := by
  have ho : o ∉ others o := Finset.notMem_erase o Finset.univ
  have h1 := Finset.powersetCard_succ_insert ho 1
  rw [Finset.insert_erase (Finset.mem_univ o)] at h1
  rw [h1, Finset.sum_union]
  · refine congrArg _ ?_
    rw [Finset.sum_image, Finset.powersetCard_one, Finset.sum_map]
    · rfl
    · intro S hS T hT hST
      have hS' : o ∉ S := fun h' => ho ((Finset.mem_powersetCard.mp hS).1 h')
      have hT' : o ∉ T := fun h' => ho ((Finset.mem_powersetCard.mp hT).1 h')
      rw [← Finset.erase_insert hS', hST, Finset.erase_insert hT']
  · refine Finset.disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS'
    exact ho ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self o T))

/-- The inequality of the optional labels with one auxiliary label. -/
theorem word_ratio_odd (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (hf0 : f o = 0)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (hc : 0 < c) (hcf : ∀ k, c ≤ skew i g (f k)) (R : ℕ)
    (x : Fin n → Site) (ha : 1 ≤ a) (hn : n = 2 * a) (h0 : 0 < word i j ν R f x Finset.univ ∅) :
    word i j ν R f x (others o) (others o) ≤ N * (word i j ν R f x Finset.univ ∅ *
      ((∑ S ∈ (others o).powersetCard 2, word i j ν R f x Finset.univ S +
        ∑ v ∈ others o, (word i j ν R f x (others o) {v} + (c ^ 2)⁻¹ * double i j ν R *
          word i j ν R (update f o g) x Finset.univ {o, v})) /
        (a * word i j ν R f x Finset.univ ∅)) ^ a) := by
  have hd : 0 < double i j ν R := (Growth.profile h hij).double_pos R
  have hu : 0 < √(axial i j ν R) / √2 :=
    div_pos (Real.sqrt_pos.mpr ((Growth.profile h hij).pos R)) (Real.sqrt_pos.mpr two_pos)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set u := √(axial i j ν R) / √2 with hud
  set d := double i j ν R with hdd
  let e (k : Fin n) : ℝ := if k = o then u else u / d
  have hco : (others o).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin]
  have hn1 : n = (n - 1) + 1 := by omega
  have hun : u ^ n = u ^ (n - 1) * u := by rw [← pow_succ, ← hn1]
  have h1 : (read ν (fun k => null i (f k)) x Finset.univ ∅).re =
      u ^ n * word i j ν R f x Finset.univ ∅ := by
    rw [word, ← hud, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin, Finset.card_empty,
      pow_zero, mul_one, mul_div_cancel₀ _ (pow_pos hu n).ne']
  -- pairs of marks
  have h2 (S : Finset (Fin n)) (hS : S ∈ (others o).powersetCard 2) : (∏ k ∈ S, e k) *
      (read ν (fun k => null i (f k)) x Finset.univ S).re = u ^ n * word i j ν R f x Finset.univ S := by
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.mp hS
    have h3 : ∏ k ∈ S, e k = (u / d) ^ 2 := by
      rw [← hS2, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase (hS1 hk))
    have h4 : (Finset.univ \ S).card + 2 = n := by
      rw [← hS2, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin]
    have h5 : u ^ n = u ^ (Finset.univ \ S).card * u ^ 2 := by rw [← pow_add, h4]
    rw [h3, word, ← hud, ← hdd, hS2, h5]
    field_simp
  -- a mark and the auxiliary label
  have h3 (v : Fin n) (hv : v ∈ others o) : (∏ k ∈ ({o, v} : Finset (Fin n)), e k) *
      (read ν (fun k => null i (f k)) x Finset.univ {o, v}).re ≤
        u ^ n * (word i j ν R f x (others o) {v} + (c ^ 2)⁻¹ * d *
          word i j ν R (update f o g) x Finset.univ {o, v}) := by
    have hvo := Finset.ne_of_mem_erase hv
    have h4 := read_square h hij hf hf0 hg hc hcf x hvo
    have h5 : ∏ k ∈ ({o, v} : Finset (Fin n)), e k = u * (u / d) := by
      rw [Finset.prod_pair hvo.symm]
      simp only [e, ite_true, ite_eq_right hvo]
    have h6 : (others o \ {v}).card + 2 = n := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), hco,
        Finset.card_singleton]
      have := (Finset.card_pos.mpr ⟨v, hv⟩).trans_eq hco
      omega
    have h7 : (Finset.univ \ ({o, v} : Finset (Fin n))).card + 2 = n := by
      rw [← Finset.card_pair hvo.symm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have h8 : u ^ n = u ^ (others o \ {v}).card * u ^ 2 := by rw [← pow_add, h6]
    have h9 : u ^ n = u ^ (Finset.univ \ ({o, v} : Finset (Fin n))).card * u ^ 2 := by
      rw [← pow_add, h7]
    rw [h5, mul_add]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [word, ← hud, ← hdd, Finset.card_singleton, pow_one, h8]
      field_simp
    · rw [word, ← hud, ← hdd, Finset.card_pair hvo.symm, h9]
      field_simp
  have h4 := read_le h hij hf x (c := e) (fun k => by
    simp only [e]
    split_ifs
    · exact hu
    · exact div_pos hu hd) ha hn (by
      rw [h1]
      exact mul_pos (pow_pos hu n) h0)
  have h5 : (∏ k, e k) * (read ν (fun k => null i (f k)) x (others o) (others o)).re =
      u ^ n * word i j ν R f x (others o) (others o) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o), Finset.prod_congr rfl fun k hk =>
      (ite_eq_right (Finset.ne_of_mem_erase hk) : e k = u / d), Finset.prod_const, hco, word,
      ← hud, ← hdd, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, hco, hun]
    simp only [e, ite_true, div_pow]
    field_simp
  have hsum : ∑ S ∈ Finset.univ.powersetCard 2, (∏ k ∈ S, e k) *
      (read ν (fun k => null i (f k)) x Finset.univ S).re ≤ u ^ n *
        (∑ S ∈ (others o).powersetCard 2, word i j ν R f x Finset.univ S +
          ∑ v ∈ others o, (word i j ν R f x (others o) {v} + (c ^ 2)⁻¹ * d *
            word i j ν R (update f o g) x Finset.univ {o, v})) := by
    rw [sum_pairs o, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_congr rfl h2).le (Finset.sum_le_sum h3)
  have hpos : 0 ≤ ∑ S ∈ Finset.univ.powersetCard 2, (∏ k ∈ S, e k) *
      (read ν (fun k => null i (f k)) x Finset.univ S).re := Finset.sum_nonneg fun S _ =>
    mul_nonneg (Finset.prod_nonneg fun k _ => by
      simp only [e]
      split_ifs
      · exact hu.le
      · exact (div_pos hu hd).le) (read_nonneg h hij hf x _ _)
  have h6 := h4.trans (pow_le_pow_left₀ (div_nonneg hpos (mul_pos ha' (by
    rw [h1]
    exact mul_pos (pow_pos hu n) h0)).le) (div_le_div_of_nonneg_right hsum (mul_pos ha' (by
      rw [h1]
      exact mul_pos (pow_pos hu n) h0)).le) a)
  rw [h1, mul_left_comm (a : ℝ), mul_div_mul_left _ _ (pow_pos hu n).ne',
    div_le_iff₀ (mul_pos (pow_pos hu n) h0)] at h6
  have h7 := mul_le_mul_of_nonneg_left (read_drop h hij hf hf0 x)
    (Finset.prod_nonneg fun k (_ : k ∈ Finset.univ) => by
      simp only [e]
      split_ifs
      · exact hu.le
      · exact (div_pos hu hd).le : 0 ≤ ∏ k, e k)
  rw [h5, mul_left_comm] at h7
  have h8 := h7.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  refine le_of_mul_le_mul_left (h8.trans_eq ?_) (pow_pos hu n)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
