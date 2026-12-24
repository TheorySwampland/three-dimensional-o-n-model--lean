module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Box

/-! A lower bound for the form of a kernel on a long box. The symbol only
has to be bounded below outside four slabs, which carry a small part of the
mass when the box is long in one direction and wide in the other two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open MeasureTheory Set Ward

variable {K : Site → ℝ} {G : Momentum → ℂ}

/-- The momenta in a slab perpendicular to one direction. -/
def slab (i : Fin 3) (B : Set ℝ) (k : Momentum) : ℝ := B.indicator 1 (k i)

/-- The points at distance at least `s` from zero. -/
def far (s : ℝ) : Set ℝ := {t | s ≤ |t|}

/-- The points at distance at most `s` from zero. -/
def near (s : ℝ) : Set ℝ := {t | |t| ≤ s}

theorem measurableSet_far (s : ℝ) : MeasurableSet (far s) :=
  (isClosed_le continuous_const continuous_abs).measurableSet

theorem measurableSet_near (s : ℝ) : MeasurableSet (near s) :=
  (isClosed_le continuous_abs continuous_const).measurableSet

theorem integrable_slab (n : Fin 3 → ℕ) (i : Fin 3) {B : Set ℝ} (hB : MeasurableSet B) :
    IntegrableOn (fun k => weight n k * slab i B k) (cube 3) := by
  have hw : IntegrableOn (weight n) (cube 3) := (continuous_weight n).integrableOn_Icc
  refine Integrable.mul_bdd (c := 1) hw
    ((measurable_one.indicator hB).comp (measurable_pi_apply i)).aestronglyMeasurable
    (.of_forall fun k => ?_)
  unfold slab
  by_cases h : k i ∈ B
  · rw [indicator_of_mem h, Pi.one_apply, norm_one]
  · rw [indicator_of_notMem h, norm_zero]
    exact zero_le_one

/-- The lengths of a box with one long direction. -/
def lengths (T l : ℕ) : Fin 3 → ℕ := ![T, l, l]

/-- The form on a long box is at least the lower bound of the symbol times the
volume, up to the share of the four slabs. -/
theorem form_lower (hG : Reads K G) {T l : ℕ} (hT : 0 < T) (hl : 0 < l) {a s₀ s δ : ℝ} (ha : 0 ≤ a)
    (h₀ : 0 < s₀) (hs : 0 ≤ s) (hδ : 0 < δ)
    (h : ∀ᵐ k ∂volume.restrict (cube 3), a ≤ (G k).re + a * (slab 0 (far s₀) k +
      slab 1 (near s) k + slab 1 (far δ) k + slab 2 (far δ) k)) :
    a * ((1 - Real.pi ^ 2 / (s₀ * T) - s * l / Real.pi - 2 * Real.pi ^ 2 / (δ * l)) * (T * l ^ 2)) ≤
      ∑ x ∈ box (lengths T l), ∑ y ∈ box (lengths T l), K (x - y) := by
  let n := lengths T l
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hp := Real.pi_pos
  have b0 := integral_slab n 0 (integral_far (n 0) h₀)
  have b1 := integral_slab n 1 (integral_near (n 1) hs)
  have b2 := integral_slab n 1 (integral_far (n 1) hδ)
  have b3 := integral_slab n 2 (integral_far (n 2) hδ)
  have i0 := integrable_slab n 0 (measurableSet_far s₀)
  have i1 := integrable_slab n 1 (measurableSet_near s)
  have i2 := integrable_slab n 1 (measurableSet_far δ)
  have i3 := integrable_slab n 2 (measurableSet_far δ)
  have iw : IntegrableOn (weight n) (cube 3) := (continuous_weight n).integrableOn_Icc
  have ig : IntegrableOn (fun k => weight n k * (G k).re) (cube 3) := by
    have := Complex.reCLM.integrable_comp (integrable_weight hG.1 n)
    refine this.congr (.of_forall fun k => ?_)
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
  have i01 : IntegrableOn (fun k => weight n k * slab 0 (far s₀) k +
    weight n k * slab 1 (near s) k) (cube 3) := i0.add i1
  have i02 : IntegrableOn (fun k => weight n k * slab 0 (far s₀) k +
    weight n k * slab 1 (near s) k + weight n k * slab 1 (far δ) k) (cube 3) := i01.add i2
  have i03 : IntegrableOn (fun k => weight n k * slab 0 (far s₀) k +
    weight n k * slab 1 (near s) k + weight n k * slab 1 (far δ) k +
      weight n k * slab 2 (far δ) k) (cube 3) := i02.add i3
  have hm : ∫ k in cube 3, a * weight n k ≤ ∫ k in cube 3, (weight n k * (G k).re +
      a * (weight n k * slab 0 (far s₀) k + weight n k * slab 1 (near s) k +
        weight n k * slab 1 (far δ) k + weight n k * slab 2 (far δ) k)) := by
    refine integral_mono_ae (iw.const_mul a)
      (ig.add (i03.const_mul a)) ?_
    filter_upwards [h] with k hk
    have := mul_le_mul_of_nonneg_left hk (weight_nonneg n k)
    linarith only [this]
  rw [integral_const_mul, integral_weight_one, integral_add ig (i03.const_mul a),
    integral_const_mul, integral_add i02 i3, integral_add i01 i2, integral_add i0 i1,
    integral_weight_re hG] at hm
  have e0 : (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
  have v0 : (n 0 : ℝ) = T := rfl
  have v1 : (n 1 : ℝ) = l := rfl
  have v2 : (n 2 : ℝ) = l := rfl
  rw [e0, Finset.prod_pair (by decide), v1, v2] at b0
  rw [e1, Finset.prod_pair (by decide), v0, v2] at b1 b2
  rw [e2, Finset.prod_pair (by decide), v0, v1] at b3
  rw [v1] at b1
  rw [Fin.prod_univ_three, v0, v1, v2] at hm
  have hb := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add b0 b1) b2) b3) ha
  have hc : 0 < (2 * Real.pi) ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  have he : (2 * Real.pi) ^ 3 * (a * ((1 - Real.pi ^ 2 / (s₀ * T) - s * l / Real.pi -
      2 * Real.pi ^ 2 / (δ * l)) * (T * l ^ 2))) =
      a * (2 * Real.pi * T * (2 * Real.pi * l) * (2 * Real.pi * l)) -
        a * (2 * Real.pi ^ 3 / s₀ * (2 * Real.pi * l * (2 * Real.pi * l)) +
          2 * s * l ^ 2 * (2 * Real.pi * T * (2 * Real.pi * l)) +
          2 * Real.pi ^ 3 / δ * (2 * Real.pi * T * (2 * Real.pi * l)) +
          2 * Real.pi ^ 3 / δ * (2 * Real.pi * T * (2 * Real.pi * l))) := by
    field_simp
    ring
  rw [he]
  have hh := hm.trans (add_le_add le_rfl hb)
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
