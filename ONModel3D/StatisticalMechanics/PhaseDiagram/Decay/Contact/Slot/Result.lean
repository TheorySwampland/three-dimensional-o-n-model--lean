module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Bridge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Limit

/-! The affinity of the field and the zero field on one bridge, plateau/affinity.md (1)
with `b = 0`: the mean of the relative weight is at most the mean of its root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick Stiffness.Predict
open QuantumFieldTheory.SpinField.NonGaussian
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
  (Inside trace trace_inside ratio clip clip_eq clip_inside)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {N : ℕ+}

omit [Fintype V] [DecidableEq V] in
theorem uniform_clip {F : (V → ℝ) → ℝ} (hF : Continuous F) :
    UniformContinuous fun q => F (clip q) := by
  have h1 : UniformContinuous (clip (I := V)) := by
    refine uniformContinuous_pi.mpr fun x => ?_
    have h2 : LipschitzWith 1 fun t : ℝ => max 0 (min 1 t) :=
      (LipschitzWith.id.const_min 1).const_max 0
    exact h2.uniformContinuous.comp (Pi.uniformContinuous_proj _ x)
  have h3 := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hF.continuousOn
  have h4 := h3.comp (h1.uniformContinuousOn (s := Set.univ)) fun q _ =>
    ⟨(clip_inside q).1, (clip_inside q).2⟩
  exact uniformContinuousOn_univ.mp h4

omit [Fintype V] [DecidableEq V] in
theorem exists_clip_le {F : (V → ℝ) → ℝ} (hF : Continuous F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q, F (clip q) ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨|B|, abs_nonneg _, fun q => (le_abs_self _).trans ((hB _
    ⟨(clip_inside q).1, (clip_inside q).2⟩).trans (le_abs_self _))⟩

omit [Fintype E] [DecidableEq V] in
/-- The partition function of the amplitudes vanishes with every amplitude. -/
theorem exists_vacuum_prod (hN : 2 ≤ N.val) (J : V → V → ℝ) (h : V → SpinSpace N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) → |vacuum J h r| ≤ B * ∏ x, |r x| := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : V → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_total (J := J) (h := h) (f := fun _ => 1) continuous_const).continuousOn
  refine ⟨|B|, abs_nonneg _, fun r hr => ?_⟩
  have h1 : |total J h (fun _ => 1) r| ≤ |B| := (hB r ⟨fun x => (abs_le.mp (hr x)).1,
    fun x => (abs_le.mp (hr x)).2⟩).trans (le_abs_self _)
  have h2 : radius N r ≤ ∏ x, |r x| := Finset.prod_le_prod₀ (fun x _ => radial_nonneg _) fun x _ => by
    rw [radial]
    exact pow_le_of_le_one (abs_nonneg _) (hr x) (by omega)
  rw [vacuum, shell, abs_mul, abs_of_nonneg (radius_nonneg r), mul_comm]
  exact mul_le_mul h1 h2 (radius_nonneg r) (abs_nonneg _)

omit [DecidableEq V] in
theorem measurable_ratio (hN : 2 ≤ N.val) (g : Bridge.Graph V E) (i : Fin N) (S : Finset V)
    (f : V → ℝ) (t : ℝ) : Measurable (ratio g i S f t) :=
  ((continuous_weight g i S f hN t).measurable.div
    (continuous_weight g i S f hN 0).measurable).div_const _

/-- The relative weight is bounded on the admissible tables. -/
theorem exists_ratio_le (g : Bridge.Graph V E) (i : Fin N) (S : Finset V) (f : V → ℝ) (t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q, Inside q → 0 ≤ ratio g i S f t q ∧ ratio g i S f t q ≤ B := by
  let T (s : ℝ) (q : V → ℝ) : ℝ := total (matrix g) (source i S f s) (fun _ => 1) (roots q)
  have hT0 (s : ℝ) (q : V → ℝ) : 0 < T s q := total_pos _
  have hTc (s : ℝ) : Continuous (T s) := (continuous_total continuous_const).comp continuous_roots
  obtain ⟨B, hB, h⟩ := exists_clip_le ((hTc t).div (hTc 0) fun q => (hT0 0 q).ne')
  have hc : 0 < Path.weight g i S f t 1 / Path.weight g i S f 0 1 :=
    div_pos (weight_pos g i S f t fun _ => zero_lt_one) (weight_pos g i S f 0 fun _ => zero_lt_one)
  refine ⟨B / (Path.weight g i S f t 1 / Path.weight g i S f 0 1), by positivity, fun q hq => ?_⟩
  have h0 := weight_real g i S f
  refine ⟨div_nonneg (div_nonneg (h0 t q hq.1) (h0 0 q hq.1)) hc.le,
    div_le_div_of_nonneg_right ?_ hc.le⟩
  have h1 := h q
  rw [clip_eq hq] at h1
  have h3 (s : ℝ) : Path.weight g i S f s q = Path.jacobian N q * T s q := by
    simp only [T]; rw [Path.weight, total_roots]
  rw [h3, h3]
  rcases eq_or_ne (Path.jacobian N q) 0 with h4 | h4
  · simpa [h4] using hB
  · rw [mul_div_mul_left _ _ h4]; exact h1

/-- plateau/affinity.md (1) for the zero field and a positive field. -/
theorem mean_le_root (hN : 2 ≤ N.val) (g : Bridge.Graph V E) (i : Fin N) (S : Finset V)
    {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ∫ q, ratio g i S f t q ∂Path.bridge g i S f ≤ ∫ q, √(ratio g i S f t q) ∂Path.bridge g i S f := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst this
    simp [Path.bridge]
  set J := matrix g
  set f' := cutoff S f
  have hf' (x : V) : 0 ≤ f' x := by simp only [f', cutoff]; split_ifs; exacts [hf x, le_rfl]
  let Z (s : ℝ) : (V → ℝ) → ℝ := vacuum J (source i S f s)
  let T (s : ℝ) (q : V → ℝ) : ℝ := total J (source i S f s) (fun _ => 1) (roots q)
  let w (s : ℝ) : (V → ℝ) → ℝ := Path.weight g i S f s
  have hT0 (s : ℝ) (q : V → ℝ) : 0 < T s q := total_pos _
  have hTc (s : ℝ) : Continuous (T s) := (continuous_total continuous_const).comp continuous_roots
  -- the weight function
  let k (q : V → ℝ) : ℝ := √(T 0 q / T t q)
  have hk0 (q : V → ℝ) : 0 < k q := Real.sqrt_pos.mpr (div_pos (hT0 0 q) (hT0 t q))
  have hkc : Continuous k := ((hTc 0).div (hTc t) fun q => (hT0 t q).ne').sqrt
  have hkc' : Continuous fun q => (k q)⁻¹ := hkc.inv₀ fun q => (hk0 q).ne'
  obtain ⟨B₁, hB₁, hkB⟩ := exists_clip_le hkc
  obtain ⟨B₂, hB₂, hkB'⟩ := exists_clip_le hkc'
  have he : ‖(EuclideanSpace.single i 1 : SpinSpace N)‖ = 1 := by simp
  have hs2 : (0:ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hlim := limit_le (J := J) (f := f') (e := EuclideanSpace.single i 1) (t := t * √2)
    (matrix_symm g) (matrix_nonneg g) hf' he (mul_pos ht hs2) (K := fun q => k (clip q))
    (uniform_clip hkc) (uniform_clip hkc') (B := max B₁ B₂)
    (fun q => (hkB q).trans (le_max_left _ _)) (fun q => (hkB' q).trans (le_max_right _ _))
    fun q => hk0 _
  have hz : field (EuclideanSpace.single i 1 : SpinSpace N) f' 0 = source i S f 0 := by
    rw [source, zero_mul]
  simp only [hz] at hlim
  set Φ : (V → ℝ) → ℝ := fun r => (k (clip fun y => r y ^ 2) * Z t r +
    (k (clip fun y => r y ^ 2))⁻¹ * Z 0 r) / 2 with hΦ
  change √(Z 0 1 / Z t 1) * opens J f' (Z t) 1 ≤ opens J f' Φ 1 at hlim
  have hsqc : Continuous fun r : V → ℝ => clip fun y => r y ^ 2 :=
    continuous_pi fun y => continuous_const.max (continuous_const.min ((continuous_apply y).pow 2))
  have hZc (s : ℝ) : Continuous (Z s) := continuous_vacuum
  have hΦc : Continuous Φ := (((hkc.comp hsqc).mul (hZc t)).add
    ((hkc'.comp hsqc).mul (hZc 0))).div_const 2
  obtain ⟨Bt, hBt, hZt⟩ := exists_vacuum_prod hN J (source i S f t)
  obtain ⟨B0, hB0, hZ0⟩ := exists_vacuum_prod hN J (source i S f 0)
  have hΦB (r : V → ℝ) (hr : ∀ x, |r x| ≤ 1) :
      |Φ r| ≤ (B₁ * Bt + B₂ * B0) * ∏ x, |r x| := by
    have h1 : |k (clip fun y => r y ^ 2) * Z t r| ≤ B₁ * (Bt * ∏ x, |r x|) := by
      rw [abs_mul, abs_of_pos (hk0 _)]
      exact mul_le_mul (hkB _) (hZt r hr) (abs_nonneg _) hB₁
    have h2 : |(k (clip fun y => r y ^ 2))⁻¹ * Z 0 r| ≤ B₂ * (B0 * ∏ x, |r x|) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hk0 _))]
      exact mul_le_mul (hkB' _) (hZ0 r hr) (abs_nonneg _) hB₂
    have h3 := abs_add_le (k (clip fun y => r y ^ 2) * Z t r)
      ((k (clip fun y => r y ^ 2))⁻¹ * Z 0 r)
    simp only [hΦ]
    rw [abs_div, abs_two]
    have h4 : 0 ≤ (B₁ * Bt + B₂ * B0) * ∏ x, |r x| := by
      have := Finset.prod_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (r x)
      positivity
    linarith
  -- both sides as chains
  have c1 := opens_chain (J := J) (f := f') g (fun _ _ => rfl) (matrix_nonneg g) (hZc t) hBt hZt
  have c2 := opens_chain (J := J) (f := f') g (fun _ _ => rfl) (matrix_nonneg g) hΦc (by positivity) hΦB
  have hwpos (s : ℝ) {q : V → ℝ} (hq : ∀ x, 0 < q x) : 0 < w s q := weight_pos g i S f s hq
  have hprod {q : V → ℝ} (hq : ∀ x, 0 < q x) : 0 < ∏ x, roots q x :=
    Finset.prod_pos fun x _ => Real.sqrt_pos.mpr (hq x)
  have hZw (s : ℝ) {q : V → ℝ} (hq : ∀ x, 0 < q x) : Z s (roots q) = (∏ x, roots q x) * w s q :=
    vacuum_roots hN g i S f s hq
  have e1 (a b : V) : ∫ q, Z t (roots q) / ∏ x, roots q x ∂trace g a b 1 =
      ∫ q, w t q ∂trace g a b 1 := integral_congr_ae ((trace_pos g a b).mono fun q hq => by
    simp only
    rw [hZw t hq, mul_div_cancel_left₀ _ (hprod hq).ne'])
  have e2 (a b : V) : ∫ q, Φ (roots q) / ∏ x, roots q x ∂trace g a b 1 =
      ∫ q, √(w 0 q * w t q) ∂trace g a b 1 := by
    refine integral_congr_ae (((trace_pos g a b).and (trace_inside g a b 1)).mono fun q hq => ?_)
    obtain ⟨hq, hq1, -⟩ := hq
    have h1 : (clip fun y => roots q y ^ 2) = q := by
      rw [show (fun y => roots q y ^ 2) = q from funext fun y => Real.sq_sqrt (hq y).le]
      exact clip_eq hq1
    have h2 : k q = √(w 0 q / w t q) := by
      have h3 (s : ℝ) : w s q = Path.jacobian N q * T s q := by
        simp only [w, T]; rw [Path.weight, total_roots]
      have h4 : 0 < Path.jacobian N q := Finset.prod_pos fun x _ => Real.rpow_pos_of_pos (hq x) _
      simp only [k]
      rw [h3, h3, mul_div_mul_left _ _ h4.ne']
    have h0 := hwpos 0 hq
    have h5 := hwpos t hq
    simp only [hΦ]
    rw [h1, hZw t hq, hZw 0 hq, h2]
    have h6 : √(w 0 q / w t q) * w t q = √(w 0 q * w t q) := by
      rw [show w 0 q * w t q = w 0 q / w t q * w t q ^ 2 by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq h5.le]
    have h7 : (√(w 0 q / w t q))⁻¹ * w 0 q = √(w 0 q * w t q) := by
      rw [← Real.sqrt_inv, inv_div, show w 0 q * w t q = w t q / w 0 q * w 0 q ^ 2 by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le]
    rw [div_div, mul_comm (2:ℝ), ← div_div, div_eq_iff two_ne_zero, div_eq_iff (hprod hq).ne',
      ← h6]
    rw [← h7] at h6
    linear_combination (∏ x, roots q x) * (-h6)
  simp only [e1] at c1
  simp only [e2] at c2
  have cut (F : V → V → ℝ) : ∑ a, ∑ b, f' a * f' b * F a b = ∑ a ∈ S, ∑ b ∈ S, f a * f b * F a b := by
    simp only [f', cutoff, ite_mul, zero_mul, mul_ite, mul_zero]
    simp
  rw [cut] at c1 c2
  -- the integrals over the bridge
  have hw1 (s : ℝ) : 0 < w s 1 := hwpos s fun _ => zero_lt_one
  have hr1 : roots (1 : V → ℝ) = 1 := by funext x; simp [roots]
  have hZ1 (s : ℝ) : Z s 1 = w s 1 := by
    have := hZw s (q := 1) fun _ => zero_lt_one
    rw [hr1] at this
    simpa using this
  rw [hZ1, hZ1] at hlim
  set c := w t 1 / w 0 1 with hc
  have hc0 : 0 < c := div_pos (hw1 t) (hw1 0)
  have hcs : √(w 0 1 / w t 1) = (√c)⁻¹ := by rw [hc, ← Real.sqrt_inv, inv_div]
  rw [hcs] at hlim
  have hrm := measurable_ratio hN g i S f t
  obtain ⟨B, hB, hr⟩ := exists_ratio_le g i S f t
  rw [(integral_bridge g i S f hN hf hrm (M := B) fun q hq => by
      rw [abs_of_nonneg (hr q hq).1]; exact (hr q hq).2).2,
    (integral_bridge g i S f hN hf hrm.sqrt (M := √B) fun q hq => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hr q hq).2).2]
  have i1 (a b : V) : ∫ q, Path.weight g i S f 0 q * ratio g i S f t q ∂trace g a b 1 =
      c⁻¹ * ∫ q, w t q ∂trace g a b 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((trace_pos g a b).mono fun q hq => ?_)
    have h0 := hwpos 0 hq
    change w 0 q * (w t q / w 0 q / c) = c⁻¹ * w t q
    field_simp
  have i2 (a b : V) : ∫ q, Path.weight g i S f 0 q * √(ratio g i S f t q) ∂trace g a b 1 =
      (√c)⁻¹ * ∫ q, √(w 0 q * w t q) ∂trace g a b 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((trace_pos g a b).mono fun q hq => ?_)
    have h0 := hwpos 0 hq
    have h1 := hwpos t hq
    change w 0 q * √(w t q / w 0 q / c) = (√c)⁻¹ * √(w 0 q * w t q)
    rw [Real.sqrt_div (by positivity), show w 0 q * w t q = w 0 q ^ 2 * (w t q / w 0 q) by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le]
    ring
  simp only [i1, i2]
  have pull (k : ℝ) (F : V → V → ℝ) : ∑ a ∈ S, ∑ b ∈ S, f a * f b * (k * F a b) =
      k * ∑ a ∈ S, ∑ b ∈ S, f a * f b * F a b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [pull, pull, ← c1, ← c2]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hw1 0).le)
  have hsq : c⁻¹ = (√c)⁻¹ * (√c)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc0.le]
  rw [hsq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  linarith

/-- The squared Hellinger distance through the loss of mass. -/
theorem root_le (hN : 2 ≤ N.val) (g : Bridge.Graph V E) (i : Fin N) (S : Finset V)
    {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ∫ q, (√(ratio g i S f t q) - 1) ^ 2 ∂Path.bridge g i S f ≤
      ∫ _q, (1 : ℝ) ∂Path.bridge g i S f - ∫ q, ratio g i S f t q ∂Path.bridge g i S f := by
  have hrm := measurable_ratio hN g i S f t
  obtain ⟨B, hB, hr⟩ := exists_ratio_le g i S f t
  have h1 := (integral_bridge g i S f hN hf hrm (M := B) fun q hq => by
    rw [abs_of_nonneg (hr q hq).1]; exact (hr q hq).2).1
  have h2 := (integral_bridge g i S f hN hf hrm.sqrt (M := √B) fun q hq => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hr q hq).2).1
  have h0 := (integral_bridge g i S f hN hf (φ := fun _ => (1:ℝ)) measurable_const (M := 1)
    fun q _ => by simp).1
  have hin : ∀ᵐ q ∂Path.bridge g i S f, 0 ≤ ratio g i S f t q := by
    refine (ae_finsetSum_measure_iff.mpr fun a _ => ae_finsetSum_measure_iff.mpr fun b _ => ?_)
    exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
      ((trace_inside g a b 1).mono fun q hq => (hr q hq.1).1)) _
  have h3 : ∫ q, (√(ratio g i S f t q) - 1) ^ 2 ∂Path.bridge g i S f =
      ∫ q, (ratio g i S f t q - 2 * √(ratio g i S f t q) + 1) ∂Path.bridge g i S f := by
    refine integral_congr_ae (hin.mono fun q hq => ?_)
    simp only
    rw [sub_sq, Real.sq_sqrt hq]
    ring
  rw [h3, integral_add (f := fun q => ratio g i S f t q - 2 * √(ratio g i S f t q))
    (h1.sub (h2.const_mul 2)) h0, integral_sub h1 (h2.const_mul 2), integral_const_mul]
  have := mean_le_root hN g i S hf ht
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
