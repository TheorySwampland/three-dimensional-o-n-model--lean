module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Nest

/-! From a point away from the ends of a tube a step stays away from the ends, up to the error,
non-gaussianity/plateau/prism.md, and the estimates of `Nested` for a tower of tubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} [LinearOrder ι] {c : ι → Fin 3 → ℝ} {δ l : ι → ℝ} {x : Space} {θ a : ℝ} {n : ℕ}

theorem room_pos (hθ : 0 < θ) (n k : ℕ) : 0 < room θ n k := by rw [room]; positivity

theorem room_succ (θ : ℝ) (n k : ℕ) : room θ n (k + 1) = room θ n k + θ / (2 * (n + 1)) := by
  rw [room, room]
  push_cast
  field_simp

theorem room_le (hθ : 0 < θ) {k : ℕ} (hk : k ≤ n) : room θ n k ≤ θ / 2 := by
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [room, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

omit [LinearOrder ι] in
theorem core_measurable (k : ℕ) (i : ι) : MeasurableSet (core c δ l θ n k i) := by
  have h1 : Continuous fun u : Space => u 2 := by fun_prop
  exact (measurableSet_slab _ _).inter
    ((isClosed_le continuous_const h1).measurableSet.inter
      (isClosed_le (h1.add continuous_const) continuous_const).measurableSet)

/-- The two ends of a tube. -/
theorem ends_le (h : Tower c δ l x θ) {k : ℕ} (hk : k < n) (i : ι) {y : Space}
    (hy : y ∈ core c δ l θ n (k + 1) i) :
    ∫⁻ u in tube c δ l i \ core c δ l θ n k i, ENNReal.ofReal (‖y - u‖⁻¹) ≤
      ENNReal.ofReal (δ i ^ 2 * (2 * (n + 1))) := by
  have hδ := h.width i
  have hl : 0 < l i := by linarith [h.shape i]
  have hθ := h.margin.1
  have hμ := room_pos hθ n k
  have hr : 0 < θ / (2 * (n + 1)) * l i := by positivity
  let s : Fin 2 → Fin 3 → ℝ := ![c i, Function.update (c i) 2 (c i 2 + l i - room θ n k * l i)]
  have hsub : tube c δ l i \ core c δ l θ n k i ⊆
      slab (s 0) (sides (δ i) (room θ n k * l i)) ∪ slab (s 1) (sides (δ i) (room θ n k * l i)) := by
    rintro u ⟨hu, hn⟩
    have h0 : u 0 ∈ Icc (c i 0) (c i 0 + δ i) := hu 0
    have h1 : u 1 ∈ Icc (c i 1) (c i 1 + δ i) := hu 1
    have h2 : u 2 ∈ Icc (c i 2) (c i 2 + l i) := hu 2
    by_cases hc : u 2 ≤ c i 2 + room θ n k * l i
    · left
      intro k'
      fin_cases k'
      exacts [h0, h1, ⟨h2.1, hc⟩]
    · right
      have h3 : c i 2 + l i < u 2 + room θ n k * l i :=
        not_le.mp fun h' => hn ⟨hu, (not_le.mp hc).le, h'⟩
      intro k'
      fin_cases k'
      · exact h0
      · exact h1
      · change u 2 ∈ Icc (c i 2 + l i - room θ n k * l i)
          (c i 2 + l i - room θ n k * l i + room θ n k * l i)
        exact ⟨by linarith, by linarith [h2.2]⟩
  have hfar : ∀ u ∈ tube c δ l i \ core c δ l θ n k i, θ / (2 * (n + 1)) * l i ≤ ‖y - u‖ := by
    rintro u ⟨hu, hn⟩
    have h1 := hy.2.1
    have h2 := hy.2.2
    rw [room_succ, add_mul] at h1 h2
    have h3 := coord_le (y - u) 2
    rw [PiLp.sub_apply] at h3
    refine le_trans ?_ h3
    by_cases hc : u 2 ≤ c i 2 + room θ n k * l i
    · exact le_abs.mpr (.inl (by linarith))
    · have h4 : c i 2 + l i < u 2 + room θ n k * l i :=
        not_le.mp fun h' => hn ⟨hu, (not_le.mp hc).le, h'⟩
      exact le_abs.mpr (.inr (by linarith))
  have hv (j : Fin 2) : volume (slab (s j) (sides (δ i) (room θ n k * l i))) =
      ENNReal.ofReal (δ i * δ i * (room θ n k * l i)) :=
    volume_slab _ _ (sides_nonneg hδ.le (by positivity))
  refine (lintegral_far ((measurableSet_slab _ _).diff (core_measurable k i)) hr y hfar).trans ?_
  refine (mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) _).trans ?_
  rw [hv, hv, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk' : (k + 1 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : k + 1 ≤ n + 1)
  calc _ = δ i ^ 2 * (2 * (k + 1)) := by rw [room]; field_simp; ring
    _ ≤ _ := by gcongr

theorem Tower.lower (h : Tower c δ l x θ) (ha : 0 < a) (hL : ∀ i, a ≤ Real.log (l i / δ i)) {k : ℕ}
    (hk : k < n) (i : ι) {y : Space} (hy : y ∈ core c δ l θ n (k + 1) i) :
    1 ≤ (∫⁻ u in core c δ l θ n k i, kernel c δ l i y u) + ENNReal.ofReal (fault θ n a) := by
  have hδ := h.width i
  have hl : 0 < l i := by linarith [h.shape i]
  have hθ := h.margin.1
  have hlog := h.log_pos i
  have h0 := h.log_margin n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set m := θ / (2 * (n + 1)) * l i with hm
  have hm0 : 0 < m := by positivity
  have hmargin : θ / (2 * (n + 1)) ≤ room θ n (k + 1) := by
    rw [room_succ]
    linarith [room_pos hθ n k]
  have hlogm : Real.log (m / δ i) = Real.log (l i / δ i) - Real.log (2 * (n + 1) / θ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    rw [hm]
    field_simp
  by_cases hc : δ i ≤ m
  · have h1 : c i 2 + m ≤ y 2 := le_trans (by
      have := mul_le_mul_of_nonneg_right hmargin hl.le
      linarith) hy.2.1
    have h2 : y 2 + m ≤ c i 2 + l i := le_trans (by
      have := mul_le_mul_of_nonneg_right hmargin hl.le
      linarith) hy.2.2
    have h3 := mass_ge hδ hc hy.1 h1 h2
    have hcm := core_measurable (c := c) (δ := δ) (l := l) (θ := θ) (n := n) k i
    have hcs : core c δ l θ n k i ⊆ tube c δ l i := inter_subset_left
    have h4 : ∫⁻ u in tube c δ l i, ENNReal.ofReal (‖y - u‖⁻¹) ≤
        (∫⁻ u in core c δ l θ n k i, ENNReal.ofReal (‖y - u‖⁻¹)) +
          ENNReal.ofReal (δ i ^ 2 * (2 * (n + 1))) := by
      rw [← lintegral_inter_add_sdiff _ (tube c δ l i) hcm, inter_eq_self_of_subset_right hcs]
      exact add_le_add le_rfl (ends_le h hk i hy)
    rw [lintegral_kernel, inter_eq_self_of_subset_right hcs]
    have hN : 0 ≤ norm δ l i := by rw [norm]; positivity
    have h5 := mul_le_mul_right (h3.trans h4) (ENNReal.ofReal (norm δ l i))
    rw [mul_add] at h5
    set I := ENNReal.ofReal (norm δ l i) *
      ∫⁻ u in core c δ l θ n k i, ENNReal.ofReal (‖y - u‖⁻¹)
    have h6 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (norm δ l i) *
        ENNReal.ofReal (δ i ^ 2 * (2 * Real.log (m / δ i) - 1)) +
          ENNReal.ofReal (norm δ l i) * ENNReal.ofReal (δ i ^ 2 *
            (2 * Real.log (2 * (n + 1) / θ) + 1)) := by
      rw [← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_mul hN]
      refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
      rw [← ENNReal.ofReal_one]
      congr 1
      rw [hlogm, norm]
      field_simp
      ring
    calc (1 : ℝ≥0∞) ≤ _ := h6
      _ ≤ I + ENNReal.ofReal (norm δ l i) * ENNReal.ofReal (δ i ^ 2 * (2 * (n + 1))) +
          ENNReal.ofReal (norm δ l i) * ENNReal.ofReal (δ i ^ 2 *
            (2 * Real.log (2 * (n + 1) / θ) + 1)) := add_le_add h5 le_rfl
      _ = I + ENNReal.ofReal (norm δ l i) * ENNReal.ofReal (δ i ^ 2 *
            (2 * (n + 1) + (2 * Real.log (2 * (n + 1) / θ) + 1))) := by
          rw [add_assoc]
          congr 1
          rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
      _ ≤ _ := add_le_add le_rfl (h.share ha hL i (by positivity) (by linarith))
  · refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.log (m / δ i) < 0 :=
      Real.log_neg (by positivity) ((div_lt_one hδ).mpr (not_le.mp hc))
    rw [fault, one_le_div ha]
    linarith [hL i]

theorem Tower.larger (h : Tower c δ l x θ) {k : ℕ} (hk : k ≤ n) {i j : ι} (hij : i ≤ j) :
    core c δ l θ n k j ⊆ core c δ l θ n k i := by
  rcases hij.eq_or_lt with rfl | hij
  · exact Subset.rfl
  · intro u hu
    refine ⟨h.nested i j hij.le hu.1, ?_⟩
    have h1 : u 2 ∈ Icc (c j 2) (c j 2 + l j) := hu.1 2
    have h2 : x 2 ∈ Icc (c j 2) (c j 2 + l j) := h.center j 2
    have h3 := (h.short i j hij).2
    have h4 := room_le h.margin.1 hk
    have hl : 0 < l i := by linarith [h.shape i, h.width i]
    have h5 := mul_le_mul_of_nonneg_right h4 hl.le
    exact ⟨by linarith [h.low i, h1.1, h2.2], by linarith [h.high i, h1.2, h2.1]⟩

/-- A tower satisfies all estimates of the chains. -/
theorem Tower.nest (h : Tower c δ l x θ) (ha : 0 < a) (hL : ∀ i, a ≤ Real.log (l i / δ i)) (n : ℕ) :
    Nested volume (kernel c δ l) (tube c δ l) (core c δ l θ n) (fun i => Metric.closedBall x (δ i))
      (ENNReal.ofReal (fault θ n a)) n where
  measurable i y := (Measurable.const_mul (by fun_prop) _).indicator (measurableSet_slab _ _)
  support i y u hu := indicator_of_notMem hu _
  core_measurable k i := core_measurable k i
  ball_measurable i := measurableSet_closedBall
  upper i y := h.upper ha hL i y
  lower k hk i y hy := h.lower ha hL hk i hy
  larger k hk i j hij u hu := h.larger hk hij hu
  near i y := h.near ha hL i y
  far i j hij y _ hy := h.far ha hL hij hy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
