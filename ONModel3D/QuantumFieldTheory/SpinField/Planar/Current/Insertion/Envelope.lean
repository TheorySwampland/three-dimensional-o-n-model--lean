module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Power

/-! The distance to the nearest spectator supplies the admissible scale. Its
square is a marked pole of one spectator, and the marked ordered product is
integrable up to total exponent three at the center, uniformly in the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory
open Stress.Geometry Stress.Insertion
open scoped ENNReal

variable {n : ℕ} {q Δ : ℝ} {L : Set (Point 2)}

/-- The marked majorant after taking a power. -/
def envelope (Δ q : ℝ) (p : Point 2) (y : Config 2 n) : ℝ≥0∞ :=
  marks (fun z => pole (q * 2) (z - p)) y * ENNReal.ofReal (orderedWeight Δ p y) ^ q

/-- Either there is no spectator, or the scale is twice the inverse distance
to a nearest one. -/
theorem nearest_scale (p : Point 2) (y : Config 2 n) (hy : ∀ i, y i ≠ p) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, 2 ≤ r * radius (y i - p)) ∧
      (r = 1 ∨ ∃ i, r = 2 / radius (y i - p)) := by
  have hr (i : Fin n) : 0 < radius (y i - p) := radius_pos (sub_ne_zero.mpr (hy i))
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i, .inl rfl⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => radius (y i - p))
      Finset.univ_nonempty
    refine ⟨2 / radius (y i - p), div_pos two_pos (hr i), fun j => ?_, .inr ⟨i, rfl⟩⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (hr i)]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) two_pos.le

theorem scale_marks (hq : 0 ≤ q) (p : Point 2) (y : Config 2 n) (hy : ∀ i, y i ≠ p) {r : ℝ}
    (hr : r = 1 ∨ ∃ i, r = 2 / radius (y i - p)) :
    ENNReal.ofReal (r ^ 2) ^ q ≤ 4 ^ q * marks (fun z => pole (q * 2) (z - p)) y := by
  rcases hr with rfl | ⟨i, rfl⟩
  · rw [one_pow, ENNReal.ofReal_one, ENNReal.one_rpow]
    have h4 : (1 : ℝ≥0∞) ≤ 4 ^ q := by
      simpa using ENNReal.rpow_le_rpow (show (1 : ℝ≥0∞) ≤ 4 by norm_num) hq
    exact one_le_mul h4 le_self_add
  · have h := radius_pos (sub_ne_zero.mpr (hy i))
    have he : ENNReal.ofReal ((2 / radius (y i - p)) ^ 2) = 4 * pole 2 (y i - p) := by
      rw [← ofReal_pole (sub_ne_zero.mpr (hy i)), ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num), Real.rpow_neg h.le]
      congr 1
      rw [div_pow, div_eq_mul_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [he, ENNReal.mul_rpow_of_nonneg _ _ hq, pole_rpow]
    refine mul_le_mul_right ?_ _
    exact (Finset.single_le_sum (f := fun j => pole (q * 2) (y j - p))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self

theorem measurable_envelope (Δ q : ℝ) (p : Point 2) :
    Measurable (envelope (n := n) Δ q p) := by
  have h₁ : Measurable fun z => pole (q * 2) (z - p) :=
    (measurable_pole _).comp (measurable_id.sub_const p)
  exact (measurable_marks h₁).mul
    ((orderedWeight_fixed Δ p n).ennreal_ofReal.pow_const q)

/-- A local bound for the power, with one constant for all centers. -/
theorem envelope_integral (hΔ : 0 < Δ) (hq : 1 ≤ q) (hs : q * (2 + Δ) < 3)
    (hL : volume L ≠ ⊤) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p : Point 2,
      ∫⁻ y in Set.univ.pi (fun _ : Fin n => L), envelope Δ q p y ≤ C := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hΔ₁ : Δ ≤ 1 := by nlinarith
  obtain ⟨M, hM, hb⟩ := marked_row (a := q * 2) (b := q * (2 * Δ)) (c := q * Δ)
    (mul_pos hq₀ hΔ) (by positivity) (by nlinarith) (by linarith) hL
  let D := (rowFactor q n * 2 ^ (q - 1)) ^ n
  have hD : D ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (rowFactor_ne_top hq n)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofNat_ne_top))
  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict L) :=
    isFiniteMeasure_restrict.mpr hL
  refine ⟨D * ∏ _i : Fin n, (2 * (n + 1) * M), ENNReal.mul_ne_top hD
    (ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)) hM), fun p => ?_⟩
  have h₁ : Measurable fun z => 1 + pole (q * Δ) (z - p) :=
    measurable_const.add ((measurable_pole _).comp (measurable_id.sub_const p))
  have h₂ : Measurable fun z => pole (q * 2) (z - p) :=
    (measurable_pole _).comp (measurable_id.sub_const p)
  have h₃ := measurable_pole (q * (2 * Δ))
  have he : (volume : Measure (Config 2 n)).restrict (Set.univ.pi fun _ => L) =
      Measure.pi fun _ : Fin n => (volume : Measure (Point 2)).restrict L :=
    Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2))) fun _ => L
  rw [he]
  calc
    _ ≤ ∫⁻ y, D * (marks (fun z => pole (q * 2) (z - p)) y *
        chain (fun z => 1 + pole (q * Δ) (z - p)) (pole (q * (2 * Δ))) y)
          ∂Measure.pi fun _ : Fin n => (volume : Measure (Point 2)).restrict L := by
      refine lintegral_mono fun y => ?_
      rw [envelope, mul_left_comm]
      exact mul_le_mul_right (ordered_power hΔ hq p y) _
    _ ≤ _ := by
      have hm : Measurable fun y : Config 2 n => marks (fun z => pole (q * 2) (z - p)) y *
          chain (fun z => 1 + pole (q * Δ) (z - p)) (pole (q * (2 * Δ))) y :=
        (measurable_marks h₂).mul (measurable_chain h₁ h₃)
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul_right (chain_lintegral h₁ h₃ h₂ le_rfl _ _ fun _ => hb p) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
