module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Target
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Result

/-! The response of a shell window is almost constant on a much smaller box, by the Newton
limit of the two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window two unit)
open Combine (IsShell)
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem point_sub (R : ℕ) (x y : Site) : point R (y - x) = point R y - point R x := by
  ext k
  simp [point, sub_div]

/-- A site of a box in the units of a larger radius. -/
theorem norm_point_le {R r : ℕ} (hR : 0 < R) {x : Site} (hx : x ∈ box r) :
    ‖point R x‖ ≤ 2 * r / R := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hk (k : Fin 3) : (point R x k) ^ 2 ≤ (r / R : ℝ) ^ 2 := by
    have h1 : (x k).natAbs ≤ r :=
      (Finset.le_sup (f := fun k => (x k).natAbs) (mem_univ k)).trans (Radial.mem_box_iff.mp hx)
    have h2 : |(x k : ℝ)| ≤ r := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    rw [← sq_abs, Tensor.point]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    change |(x k : ℝ) / R| ≤ _
    rw [abs_div, abs_of_pos hR']
    exact div_le_div_of_nonneg_right h2 hR'.le
  refine abs_le_of_sq_le_sq ?_ (by positivity) |> (le_abs_self _).trans
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (sum_le_sum fun k _ => hk k).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (2 * r / R : ℝ) ^ 2 = 4 * (r / R : ℝ) ^ 2 := by ring
  rw [this]
  push_cast
  nlinarith [sq_nonneg (r / R : ℝ)]

/-- A small shift hardly changes the two-point function on a shell. -/
theorem charge_shift (hn : Ratio.Far.Newtonian i j ν) (hpos : ∀ R, 0 < axial i j ν R) {a b η : ℝ}
    (ha : 0 < a) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℕ in atTop, ∀ x y : Site,
      ‖point R x‖ ≤ δ → a ≤ ‖point R y‖ → ‖point R y‖ ≤ b →
        |charge i j 1 ν (y - x) - charge i j 1 ν y| ≤ η * charge i j 1 ν y := by
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨1, one_pos, .of_forall fun R x y _ h1 h2 => absurd (ha.trans_le (h1.trans h2)) (not_lt.mpr hb)⟩
  set ζ := min 1 η
  have hζ : 0 < ζ := lt_min one_pos hη
  set δ := min (a / 2) (ζ * a ^ 2 / (16 * b))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hn (a / 2) (b + a) (ζ / (16 * b)) (half_pos ha) (by positivity)]
    with R hR x y hx hy hy'
  have hg := hpos R
  have d1 : δ ≤ a / 2 := min_le_left _ _
  have d2 : δ ≤ ζ * a ^ 2 / (16 * b) := min_le_right _ _
  have h1 := norm_sub_norm_le (point R y) (point R x)
  have h2 := norm_sub_le (point R y) (point R x)
  rw [← point_sub] at h1 h2
  have hlow : a / 2 ≤ ‖point R (y - x)‖ := by linarith
  have e1 := hR (y - x) hlow (by linarith)
  have e2 := hR y (by linarith) (by linarith)
  have hs : |‖point R (y - x)‖⁻¹ - ‖point R y‖⁻¹| ≤ ζ / (8 * b) := by
    have hp1 : 0 < ‖point R (y - x)‖ := by linarith
    have hp2 : 0 < ‖point R y‖ := by linarith
    have h3 : |‖point R y‖ - ‖point R (y - x)‖| ≤ δ := by
      rw [abs_le]
      have h4 := norm_sub_norm_le (point R (y - x)) (point R y)
      rw [point_sub, sub_sub_cancel_left, norm_neg, ← point_sub] at h4
      constructor <;> linarith
    rw [inv_sub_inv hp1.ne' hp2.ne', abs_div, abs_of_pos (by positivity : 0 < ‖point R (y - x)‖ * ‖point R y‖),
      div_le_iff₀ (by positivity)]
    calc _ ≤ ζ * a ^ 2 / (16 * b) := h3.trans d2
      _ = ζ / (8 * b) * (a / 2 * a) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hlow hy ha.le hp1.le) (by positivity)
  set u := charge i j 1 ν (y - x) / axial i j ν R with hu
  set v := charge i j 1 ν y / axial i j ν R with hv
  have hv1 : 1 / (2 * b) ≤ v := by
    have h5 : b⁻¹ ≤ ‖point R y‖⁻¹ := inv_anti₀ (by linarith) hy'
    have h6 := (abs_le.mp e2).1
    have h7 : ζ / (16 * b) ≤ 1 / (16 * b) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have h8 : b⁻¹ - 1 / (16 * b) = 15 / (16 * b) := by field_simp; ring
    have h9 : 1 / (2 * b) ≤ 15 / (16 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have huv : |u - v| ≤ η * v := by
    have h5 : |u - v| ≤ ζ / (4 * b) := by
      have h6 := abs_add_three (u - ‖point R (y - x)‖⁻¹) (‖point R (y - x)‖⁻¹ - ‖point R y‖⁻¹)
        (‖point R y‖⁻¹ - v)
      rw [abs_sub_comm (‖point R y‖⁻¹) v] at h6
      have h7 : u - ‖point R (y - x)‖⁻¹ + (‖point R (y - x)‖⁻¹ - ‖point R y‖⁻¹) +
          (‖point R y‖⁻¹ - v) = u - v := by ring
      rw [h7] at h6
      have h8 : ζ / (16 * b) + ζ / (8 * b) + ζ / (16 * b) = ζ / (4 * b) := by field_simp; ring
      linarith
    refine h5.trans ?_
    calc ζ / (4 * b) ≤ ζ * (1 / (2 * b)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left hζ.le (by positivity) (by linarith)
      _ ≤ η * v := mul_le_mul (min_le_right _ _) hv1 (by positivity) hη.le
  have e3 : charge i j 1 ν (y - x) = u * axial i j ν R := (div_mul_cancel₀ _ hg.ne').symm
  have e4 : charge i j 1 ν y = v * axial i j ν R := (div_mul_cancel₀ _ hg.ne').symm
  rw [e3, e4, ← sub_mul, abs_mul, abs_of_pos hg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right huv hg.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
