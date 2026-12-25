module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Upper

/-! The mass of the Newton kernel in a thin tube from a point away from its ends is at least
twice the logarithm of its shape, non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

/-- A lower bound of the inverse length of a vector with small transverse part. -/
def spike (δ h : ℝ) : ℝ := h⁻¹ - δ ^ 2 * (h ^ 3)⁻¹

theorem spike_nonneg {δ h : ℝ} (hδ : 0 < δ) (h1 : δ ≤ h) : 0 ≤ spike δ h := by
  have h0 : 0 < h := hδ.trans_le h1
  have h2 : spike δ h = (h ^ 2 - δ ^ 2) * (h ^ 3)⁻¹ := by rw [spike]; field_simp
  rw [h2]
  have : δ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hδ.le h1 2
  exact mul_nonneg (by linarith) (by positivity)

theorem spike_integral {δ m : ℝ} (hδ : 0 < δ) (hm : δ ≤ m) :
    Real.log (m / δ) - 1 / 2 ≤ ∫ h in δ..m, spike δ h := by
  have hm0 := hδ.trans_le hm
  have hd (h : ℝ) (hh : h ∈ uIcc δ m) :
      HasDerivAt (fun h => Real.log h + δ ^ 2 / 2 * (h ^ 2)⁻¹) (spike δ h) h := by
    rw [uIcc_of_le hm] at hh
    have h0 : h ≠ 0 := (hδ.trans_le hh.1).ne'
    have h1 := (Real.hasDerivAt_log h0).add (((hasDerivAt_pow 2 h).inv (pow_ne_zero 2 h0)).const_mul
      (δ ^ 2 / 2))
    refine h1.congr_deriv ?_
    rw [spike]
    field_simp
    ring
  have hc : ContinuousOn (spike δ) (uIcc δ m) := by
    rw [uIcc_of_le hm]
    unfold spike
    refine ContinuousOn.sub (continuousOn_inv₀.mono fun h hh => (hδ.trans_le hh.1).ne')
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun h hh => ?_))
    exact pow_ne_zero 3 (hδ.trans_le hh.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    Real.log_div hm0.ne' hδ.ne']
  have h1 : δ ^ 2 / 2 * (δ ^ 2)⁻¹ = 1 / 2 := by field_simp
  have h2 : 0 ≤ δ ^ 2 / 2 * (m ^ 2)⁻¹ := by positivity
  rw [h1]
  linarith

/-- Both sides of the point. -/
theorem sides_ge {δ m l X c : ℝ} (hδ : 0 < δ) (hm : δ ≤ m) (h1 : c + m ≤ X) (h2 : X + m ≤ c + l) :
    ENNReal.ofReal (2 * Real.log (m / δ) - 1) ≤ ∫⁻ t in Icc c (c + l),
      (if δ ≤ |t - X| ∧ |t - X| ≤ m then ENNReal.ofReal (spike δ |t - X|) else 0) := by
  let f (h : ℝ) : ℝ≥0∞ := if δ ≤ |h| ∧ |h| ≤ m then ENNReal.ofReal (spike δ |h|) else 0
  have hf : Measurable f := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isClosed_le continuous_abs continuous_const).measurableSet
    · unfold spike; fun_prop
  have h3 : ENNReal.ofReal (Real.log (m / δ) - 1 / 2) ≤ ∫⁻ h in Icc δ m, f h := by
    have h4 : ∫⁻ h in Icc δ m, f h = ∫⁻ h in Icc δ m, ENNReal.ofReal (spike δ h) :=
      setLIntegral_congr_fun measurableSet_Icc fun h hh => by
        simp only [f, abs_of_pos (hδ.trans_le hh.1)]
        rw [ite_eq_left ⟨hh.1, hh.2⟩]
    have hc : ContinuousOn (spike δ) (Icc δ m) := by
      unfold spike
      refine ContinuousOn.sub (continuousOn_inv₀.mono fun h hh => (hδ.trans_le hh.1).ne')
        (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun h hh => ?_))
      exact pow_ne_zero 3 (hδ.trans_le hh.1).ne'
    rw [h4, interval_lintegral hm hc fun h hh => spike_nonneg hδ hh.1]
    exact ENNReal.ofReal_le_ofReal (spike_integral hδ hm)
  have h5 : ∫⁻ h in Icc (-m) (-δ), f h = ∫⁻ h in Icc δ m, f h := by
    have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Icc (-m) (-δ))
    have he : (Neg.neg ⁻¹' Icc (-m) (-δ) : Set ℝ) = Icc δ m := by
      ext u
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [he] at hp
    rw [← hp]
    exact lintegral_congr fun u => by simp only [f, abs_neg]
  have h6 : ∫⁻ t in Icc c (c + l), f (t - X) = ∫⁻ h in Icc (c - X) (c + l - X), f h := by
    have hp := (measurePreserving_sub_right (volume : Measure ℝ) X).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight X).measurableEmbedding f (Icc (c - X) (c + l - X))
    have he : ((fun t => t - X) ⁻¹' Icc (c - X) (c + l - X) : Set ℝ) = Icc c (c + l) := by
      ext u
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [he] at hp
    exact hp
  have h7 : Icc (-m) (-δ) ∪ Icc δ m ⊆ Icc (c - X) (c + l - X) := by
    rintro h (h | h) <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have h8 : Disjoint (Icc (-m) (-δ)) (Icc δ m) :=
    disjoint_left.mpr fun h h1 h2 => by linarith [h1.2, h2.1]
  calc ENNReal.ofReal (2 * Real.log (m / δ) - 1) =
        ENNReal.ofReal (Real.log (m / δ) - 1 / 2 + (Real.log (m / δ) - 1 / 2)) := by congr 1; ring
    _ ≤ ENNReal.ofReal (Real.log (m / δ) - 1 / 2) + ENNReal.ofReal (Real.log (m / δ) - 1 / 2) :=
        ENNReal.ofReal_add_le
    _ ≤ (∫⁻ h in Icc (-m) (-δ), f h) + ∫⁻ h in Icc δ m, f h := add_le_add (h5 ▸ h3) h3
    _ = ∫⁻ h in Icc (-m) (-δ) ∪ Icc δ m, f h := (lintegral_union measurableSet_Icc h8).symm
    _ ≤ ∫⁻ h in Icc (c - X) (c + l - X), f h := lintegral_mono_set h7
    _ = _ := h6.symm

/-- The kernel over a tube from a point away from its ends. -/
theorem mass_ge {δ m l : ℝ} (hδ : 0 < δ) (hm : δ ≤ m) {c : Fin 3 → ℝ} {X : Space}
    (hX : X ∈ slab c (sides δ l)) (h1 : c 2 + m ≤ X 2) (h2 : X 2 + m ≤ c 2 + l) :
    ENNReal.ofReal (δ ^ 2 * (2 * Real.log (m / δ) - 1)) ≤
      ∫⁻ u in slab c (sides δ l), ENNReal.ofReal (‖X - u‖⁻¹) := by
  let f : Fin 3 → ℝ → ℝ≥0∞ := ![fun _ => 1, fun _ => 1,
    fun t => if δ ≤ |t - X 2| ∧ |t - X 2| ≤ m then ENNReal.ofReal (spike δ |t - X 2|) else 0]
  have hf (k : Fin 3) : Measurable (f k) := by
    fin_cases k
    · exact measurable_const
    · exact measurable_const
    · refine Measurable.ite ?_ ?_ measurable_const
      · have hc : Continuous fun t : ℝ => |t - X 2| := by fun_prop
        exact (isClosed_le continuous_const hc).measurableSet.inter
          (isClosed_le hc continuous_const).measurableSet
      · unfold spike; fun_prop
  have h3 : ENNReal.ofReal (δ ^ 2 * (2 * Real.log (m / δ) - 1)) ≤
      ∫⁻ u in slab c (sides δ l), ∏ k, f k (u k) := by
    rw [lintegral_slab _ _ _ hf, Fin.prod_univ_three]
    have h1' (c : ℝ) : ∫⁻ _t in Icc c (c + δ), (1 : ℝ≥0∞) = ENNReal.ofReal δ := by simp
    have h4 : (∫⁻ t in Icc (c 0) (c 0 + sides δ l 0), f 0 t) = ENNReal.ofReal δ := h1' (c 0)
    have h5 : (∫⁻ t in Icc (c 1) (c 1 + sides δ l 1), f 1 t) = ENNReal.ofReal δ := h1' (c 1)
    rw [h4, h5, sq, ENNReal.ofReal_mul (show 0 ≤ δ * δ by positivity), ENNReal.ofReal_mul hδ.le]
    exact mul_le_mul_right (sides_ge hδ hm h1 h2) _
  refine h3.trans (setLIntegral_mono' (measurableSet_slab _ _) fun u hu => ?_)
  rw [Fin.prod_univ_three]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  split_ifs with h
  · refine ENNReal.ofReal_le_ofReal ?_
    set t := |u 2 - X 2| with ht
    have ht0 : 0 < t := hδ.trans_le h.1
    have h4 (k : Fin 3) (hk : sides δ l k = δ) : (X k - u k) ^ 2 ≤ δ ^ 2 := by
      have h5 := hX k
      have h6 := hu k
      rw [hk] at h5 h6
      exact sq_le_sq' (by linarith [h5.1, h6.2]) (by linarith [h5.2, h6.1])
    have h5 : ‖X - u‖ ≤ t + δ ^ 2 / t := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h6 : (X 2 - u 2) ^ 2 = t ^ 2 := by rw [ht, sq_abs]; ring
      have h7 : (t + δ ^ 2 / t) ^ 2 = t ^ 2 + 2 * δ ^ 2 + (δ ^ 2 / t) ^ 2 := by field_simp; ring
      rw [h6, h7]
      nlinarith [h4 0 rfl, h4 1 rfl, sq_nonneg (δ ^ 2 / t)]
    have h8 : 0 < ‖X - u‖ := by
      have h9 := coord_le (X - u) 2
      rw [PiLp.sub_apply, abs_sub_comm] at h9
      exact ht0.trans_le h9
    refine le_trans ?_ (inv_anti₀ h8 h5)
    have h9 : (t + δ ^ 2 / t)⁻¹ = t / (t ^ 2 + δ ^ 2) := by field_simp
    have h10 : spike δ t = (t ^ 2 - δ ^ 2) / t ^ 3 := by rw [spike]; field_simp
    rw [h9, h10, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (δ ^ 2)]
  · exact zero_le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
