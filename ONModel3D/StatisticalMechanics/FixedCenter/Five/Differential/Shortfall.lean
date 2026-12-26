module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Unit
import Mathlib.Tactic.Linarith

/-! A large ratio on the low part of a coordinate line forces a loss in the
ordinary derivative of the monotone target map. The integral controls every
point of the exceptional set, hence its length, without selecting a last point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set

local notation "U" => Icc (0 : ℝ) 1

/-- A ratio above two at or below the cutoff. -/
def small (r x y : ℝ) : ℝ := if x ≤ r ∧ 2 * y < x then 1 else 0

/-- The one-sided squared deficit of the diagonal derivative below the cutoff. -/
def shortfall (r x j : ℝ) : ℝ := if x ≤ r then max (1 - j) 0 ^ 2 else 0

theorem small_bounds (r x y : ℝ) : small r x y ∈ U := by
  unfold small
  split <;> simp

theorem shortfall_nonneg (r x j : ℝ) : 0 ≤ shortfall r x j :=
  ite_nonneg (sq_nonneg _) le_rfl

theorem shortfall_le (r x : ℝ) {j : ℝ} (hj : 0 ≤ j) : shortfall r x j ≤ 1 := by
  unfold shortfall
  split
  · exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
  · exact zero_le_one

theorem measurable_small {α : Type*} [MeasurableSpace α] {x y : α → ℝ}
    (r : ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => small r (x z) (y z) :=
  Measurable.ite ((measurableSet_le hx measurable_const).inter
    (measurableSet_lt (hy.const_mul 2) hx)) measurable_const measurable_const

theorem measurable_shortfall {α : Type*} [MeasurableSpace α] {x j : α → ℝ}
    (r : ℝ) (hx : Measurable x) (hj : Measurable j) :
    Measurable fun z => shortfall r (x z) (j z) :=
  Measurable.ite (measurableSet_le hx measurable_const)
    (((measurable_const.sub hj).max measurable_const).pow_const 2) measurable_const

theorem integrable_small {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {x y : α → ℝ} (r : ℝ) (hx : Measurable x) (hy : Measurable y) :
    Integrable (fun z => small r (x z) (y z)) μ :=
  (integrable_const (1:ℝ)).mono' (measurable_small r hx hy).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (small_bounds _ _ _).1]
      exact (small_bounds _ _ _).2)

variable {T D : ℝ → ℝ} {r : ℝ}

theorem integrable_shortfall (r : ℝ) (hm : MonotoneOn T U) (hD : Measurable D)
    (hd : ∀ᵐ t ∂volume.restrict U, HasDerivAt T (D t) t) :
    IntegrableOn (fun t => shortfall r t (D t)) U := by
  refine (integrable_const (1:ℝ)).mono'
    (measurable_shortfall r measurable_id hD).aestronglyMeasurable ?_
  filter_upwards [hd, (monotone_derivative zero_le_one hm).2.1] with t ht ht0
  rw [Real.norm_eq_abs, abs_of_nonneg (shortfall_nonneg _ _ _)]
  exact shortfall_le _ _ (ht.deriv ▸ ht0)

theorem small_length (hT : Measurable T) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ U, t ≤ r → 2 * T t < t → t ≤ b) :
    (∫ t in U, small r t (T t)) ≤ b := by
  let A := {t | t ≤ r ∧ 2 * T t < t}
  have hA : MeasurableSet A := (measurableSet_le measurable_id measurable_const).inter
    (measurableSet_lt (hT.const_mul 2) measurable_id)
  have hsub : U ∩ A ⊆ Icc (0:ℝ) b := fun t ht => ⟨ht.1.1, h t ht.1 ht.2.1 ht.2.2⟩
  have he : (fun t => small r t (T t)) = A.indicator (fun _ => (1:ℝ)) := by
    ext t
    simp [A, small, indicator]
  rw [he, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  refine (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne).trans_eq ?_
  rw [Real.volume_real_Icc, sub_zero, max_eq_left hb]

/-- The tangent inequality `3/4 - D ≤ (1 - D)₊²` integrates to the factor four
at a point where the target is below half the coordinate. -/
theorem small_length_le_shortfall (hT : Measurable T) (hm : MonotoneOn T U) (h0 : 0 ≤ T 0)
    (hD : Measurable D) (hd : ∀ᵐ t ∂volume.restrict U, HasDerivAt T (D t) t) :
    (∫ t in U, small r t (T t)) ≤ 4 * ∫ t in U, shortfall r t (D t) := by
  have hi := integrable_shortfall r hm hD hd
  have hn (t : ℝ) := shortfall_nonneg r t (D t)
  refine small_length hT (mul_nonneg (by norm_num) (integral_nonneg hn)) ?_
  intro t ht htr hbad
  have hsub : Icc (0:ℝ) t ⊆ U := Icc_subset_Icc le_rfl ht.2
  obtain ⟨hi', -, hle⟩ := monotone_derivative ht.1 (hm.mono hsub)
  have hde : deriv T =ᵐ[volume.restrict (Icc 0 t)] D :=
    (ae_restrict_of_ae_restrict_of_subset hsub hd).mono fun _ hx => hx.deriv
  have h1 : (∫ x in Icc 0 t, (3/4 - D x)) ≤ ∫ x in U, shortfall r x (D x) := by
    refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ hn) (Filter.Eventually.of_forall hsub))
    refine setIntegral_mono_on ((integrable_const _).sub (hi'.congr hde))
      (hi.mono_set hsub) measurableSet_Icc fun x hx => ?_
    rw [shortfall, ite_eq_left (hx.2.trans htr)]
    rcases le_total 1 (D x) with hd' | hd'
    · rw [max_eq_right (sub_nonpos.mpr hd')]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hd')]
      linarith only [sq_nonneg (D x - 1/2)]
  rw [integral_sub (integrable_const _) (hi'.congr hde), setIntegral_const,
    Real.volume_real_Icc, sub_zero, max_eq_left ht.1, smul_eq_mul, ← integral_congr_ae hde] at h1
  linarith only [h1, hle, h0, hbad]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
