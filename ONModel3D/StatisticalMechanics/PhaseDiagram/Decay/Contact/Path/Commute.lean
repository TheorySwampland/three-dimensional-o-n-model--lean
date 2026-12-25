module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Solve

/-! Chains between any pairs of sites commute, and multiplication by the squared
radius left at `x` cuts a chain at `x`. These are the integration of several
chains in any order and the cut identity of traceaxis/active.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type}

/-- Multiplication by the squared radius left at `x`. -/
def scale (x : I) (f : (I → ℝ) → ℂ) (q : I → ℝ) : ℂ := (q x : ℂ) * f q

theorem Good.scale {f : (I → ℝ) → ℂ} (hf : Good f) (x : I) : Good (scale x f) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨(Complex.measurable_ofReal.comp (measurable_pi_apply x)).mul hf.measurable, M,
    fun q hq => ?_⟩
  rw [Path.scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq.1 x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hq.2 x)).trans (hM q hq)

theorem Good.ite {f : (I → ℝ) → ℂ} (hf : Good f) (p : Prop) [Decidable p] :
    Good (if p then f else fun _ => 0) := by
  split_ifs
  exacts [hf, Good.zero]

variable [Fintype I] [DecidableEq I]

theorem rest_congr (a : I) {f h : (I → ℝ) → ℂ} (he : ∀ q, Inside q → f q = h q) (q : I → ℝ) :
    rest a f q = rest a h q := carry_congr _ a a he q

omit [Fintype I] in
private theorem integrable_section {f : (I → ℝ) → ℂ} (hf : Good f) {q : I → ℝ} (hq : Inside q)
    {a c : I} (hac : a ≠ c) : Integrable
      (Function.uncurry fun t s => f (Function.update (Function.update q a t) c s))
      ((volume.restrict (Set.Ioo 0 (q a))).prod (volume.restrict (Set.Ioo 0 (q c)))) := by
  obtain ⟨M, hM⟩ := hf.bound
  have hm : Measurable fun p : ℝ × ℝ => Function.update (Function.update q a p.1) c p.2 := by
    refine Measurable.of_eval fun x => ?_
    by_cases hx : x = c
    · subst hx; simpa using measurable_snd
    by_cases hy : x = a
    · subst hy; simpa [hx] using measurable_fst
    · simp [hx, hy]
  refine Integrable.of_bound (hf.measurable.comp hm).aestronglyMeasurable M ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp => ?_
  exact hM _ ((hq.update a hp.1.1.le hp.1.2.le).update c hp.2.1.le
    (by rw [Function.update_of_ne hac.symm]; exact hp.2.2.le))

theorem rest_comm (a c : I) {f : (I → ℝ) → ℂ} (hf : Good f) {q : I → ℝ} (hq : Inside q) :
    rest a (rest c f) q = rest c (rest a f) q := by
  by_cases hac : a = c
  · rw [hac]
  have h1 (b d : I) (hbd : b ≠ d) : rest b (rest d f) q = ∫ t in Set.Ioo 0 (q b),
      ∫ s in Set.Ioo 0 (q d), f (Function.update (Function.update q b t) d s) := by
    rw [rest_eq b hq (hf.rest d)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [rest_eq d (hq.update b ht.1.le ht.2.le) hf, Function.update_of_ne hbd.symm]
  rw [h1 a c hac, h1 c a (Ne.symm hac), integral_integral_swap (integrable_section hf hq hac)]
  refine integral_congr_ae (Eventually.of_forall fun s => integral_congr_ae
    (Eventually.of_forall fun t => ?_))
  simp only [Function.update_comm (Ne.symm hac)]

private theorem triangle {φ : ℝ → ℂ} (hφ : Measurable φ) {M r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ s, 0 < s → s < r → ‖φ s‖ ≤ M) :
    (r : ℂ) * ∫ s in Set.Ioo 0 r, φ s =
      (∫ s in Set.Ioo 0 r, (s : ℂ) * φ s) + ∫ t in Set.Ioo 0 r, ∫ s in Set.Ioo 0 t, φ s := by
  have hφi : Integrable φ (volume.restrict (Set.Ioo 0 r)) :=
    Integrable.of_bound hφ.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hM s hs.1 hs.2)
  have hsi : Integrable (fun s : ℝ => (s : ℂ) * φ s) (volume.restrict (Set.Ioo 0 r)) :=
    Integrable.of_bound (Complex.measurable_ofReal.mul hφ).aestronglyMeasurable (r * M)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact mul_le_mul hs.2.le (hM s hs.1 hs.2) (norm_nonneg _) hr)
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hint : Integrable (Function.uncurry fun t s => S.indicator (fun p => φ p.2) (t, s))
      ((volume.restrict (Set.Ioo 0 r)).prod (volume.restrict (Set.Ioo 0 r))) :=
    (hφi.comp_snd (volume.restrict (Set.Ioo 0 r))).indicator hS
  have hswap := integral_integral_swap hint
  have hl : ∫ t in Set.Ioo 0 r, ∫ s in Set.Ioo 0 r, S.indicator (fun p => φ p.2) (t, s) =
      ∫ t in Set.Ioo 0 r, ∫ s in Set.Ioo 0 t, φ s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have : (fun s => S.indicator (fun p => φ p.2) (t, s)) = (Set.Iio t).indicator φ := by
      funext s
      simp [S, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Iio]
    congr 2
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
  have hr' : ∫ s in Set.Ioo 0 r, ∫ t in Set.Ioo 0 r, S.indicator (fun p => φ p.2) (t, s) =
      ∫ s in Set.Ioo 0 r, ((r : ℂ) - s) * φ s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have : (fun t => S.indicator (fun p => φ p.2) (t, s)) =
        (Set.Ioi s).indicator fun _ => φ s := by
      funext t
      simp [S, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Ioi, setIntegral_const]
    have hi : Set.Ioo 0 r ∩ Set.Ioi s = Set.Ioo s r := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [hi, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2.le),
      Complex.real_smul, Complex.ofReal_sub]
  rw [← hl, hswap, hr', ← integral_add hsi, ← integral_const_mul]
  · exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  · simp only [sub_mul]
    exact (hφi.const_mul (r : ℂ)).sub hsi

/-- The cut of one stay. -/
theorem scale_rest (x a : I) {f : (I → ℝ) → ℂ} (hf : Good f) {q : I → ℝ} (hq : Inside q) :
    scale x (rest a f) q = rest a (scale x f) q + if a = x then rest x (rest x f) q else 0 := by
  by_cases h : a = x
  · subst h
    rw [ite_eq_left rfl, scale, rest_eq a hq hf, rest_eq a hq (hf.scale a), rest_eq a hq (hf.rest a)]
    obtain ⟨M, hM⟩ := hf.bound
    rw [triangle (φ := fun s => f (Function.update q a s)) (hf.measurable.comp (measurable_update q))
      (hq.1 a) fun s h0 h1 => hM _ (hq.update a h0.le h1.le)]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun s => by simp [scale])
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [rest_eq a (hq.update a ht.1.le ht.2.le) hf]
      simp
  · rw [ite_eq_right h, add_zero, scale, rest_eq a hq hf, rest_eq a hq (hf.scale x),
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp [scale, Ne.symm h])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
