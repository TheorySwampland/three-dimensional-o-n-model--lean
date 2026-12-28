module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Potential

/-! Row bounds for poles at the two ends of a pair. On a ball comparable with
the width every term gains the volume minus one full magnetic exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory Metric
open Stress.Insertion
open scoped ENNReal

variable {b h t : ℝ} {L : Set (Point 2)}

/-- The fixed weight with one pole at each end. -/
def endWeight (b : ℝ) (u w z : Point 2) : ℝ≥0∞ := 1 + pole b (z - u) + pole b (z - w)

theorem measurable_endWeight (b : ℝ) (u w : Point 2) : Measurable (endWeight b u w) := by
  have hm (e : Point 2) : Measurable fun z => pole b (z - e) :=
    (measurable_pole b).comp (measurable_id.sub_const e)
  exact (measurable_const.add (hm u)).add (hm w)

/-- A common bound for the volume and one pole controls the whole row. -/
theorem end_row {M : ℝ≥0∞} (h₀ : volume L ≤ M)
    (h₁ : ∀ e : Point 2, ∫⁻ z in L, pole b (z - e) ≤ M) (u w : Point 2) :
    RowBound (endWeight b u w) (pole b) (fun _ => 0) (volume.restrict L) (3 * M) := by
  have hm (e : Point 2) : Measurable fun z => pole b (z - e) :=
    (measurable_pole b).comp (measurable_id.sub_const e)
  have h3 : M ≤ 3 * M := le_mul_of_one_le_left zero_le (by norm_num)
  refine ⟨?_, fun e => (h₁ e).trans h3, ?_, fun e => ?_⟩
  · have hs : Measurable fun z => (1 : ℝ≥0∞) + pole b (z - u) := measurable_const.add (hm u)
    unfold endWeight
    rw [lintegral_add_left hs, lintegral_add_left measurable_const, setLIntegral_one]
    calc
      _ ≤ M + M + M := add_le_add (add_le_add h₀ (h₁ u)) (h₁ w)
      _ = _ := by ring
  · simp
  · simp

theorem fixed_row (hb : 0 < b) (hb' : b < 3) (hL : volume L ≠ ⊤) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ u w : Point 2,
      RowBound (endWeight b u w) (pole b) (fun _ => 0) (volume.restrict L) M := by
  refine ⟨3 * (volume L + cost b 1 L), ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.mpr ⟨hL, cost_ne_top _ _ _⟩), fun u w => ?_⟩
  exact end_row le_self_add
    (fun e => (pole_lintegral hb hb' hL one_pos e).trans le_add_self) u w

/-- The coefficient on a ball after the power of its width is removed. -/
def ballCost (b t : ℝ) : ℝ :=
  t ^ 3 * volume.real (ball (0 : Point 2) 1) + radialMass b

theorem ballCost_nonneg (b : ℝ) (ht : 0 ≤ t) : 0 ≤ ballCost b t :=
  add_nonneg (mul_nonneg (pow_nonneg ht 3) measureReal_nonneg) (radialMass_nonneg b)

private theorem ball_volume (p : Point 2) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    volume.real (closedBall p (t * h)) =
      t ^ 3 * volume.real (ball (0 : Point 2) 1) * h ^ (3 : ℝ) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [Measure.addHaar_real_closedBall _ _ (mul_nonneg ht hh), hd, mul_pow,
    show h ^ (3 : ℝ) = h ^ 3 by exact_mod_cast Real.rpow_natCast h 3]
  ring

theorem ball_row (hb : 0 < b) (hb' : b < 3) (hh : 0 < h) (h1 : h ≤ 1) (ht : 0 ≤ t)
    (p u w : Point 2) :
    RowBound (endWeight b u w) (pole b) (fun _ => 0)
      (volume.restrict (closedBall p (t * h)))
      (3 * (ENNReal.ofReal (ballCost b t) * ENNReal.ofReal (h ^ (3 - b)))) := by
  have hp : 0 ≤ h ^ (3 - b) := Real.rpow_nonneg hh.le _
  have hv : volume (closedBall p (t * h)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hc := measureReal_nonneg (μ := (volume : Measure (Point 2))) (s := ball 0 1)
  have hm := radialMass_nonneg b
  rw [← ENNReal.ofReal_mul (ballCost_nonneg b ht)]
  refine end_row ?_ (fun e => ?_) u w
  · rw [← ENNReal.ofReal_toReal hv]
    refine ENNReal.ofReal_le_ofReal ?_
    change volume.real (closedBall p (t * h)) ≤ _
    rw [ball_volume p hh.le ht]
    have he : h ^ (3 : ℝ) ≤ h ^ (3 - b) :=
      Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
    exact mul_le_mul (le_add_of_nonneg_right hm) he (Real.rpow_nonneg hh.le _)
      (ballCost_nonneg b ht)
  · refine (pole_lintegral hb hb' hv hh e).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [ball_volume p hh.le ht, ballCost, mul_assoc, ← Real.rpow_add hh,
      show (3 : ℝ) + -b = 3 - b by ring]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
