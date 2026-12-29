module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every critical cluster law has an integrable short-distance bound on
the plane and a summable covariance at equally spaced times. No supporting
power of the law is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Collision NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

/-- Total covariance of all nonzero time steps of length twice `s`. -/
def tail (Q : FieldLaw 2) (s : ℝ) : ℝ :=
  ∑' m : ℤ, if m = 0 then 0 else line Q (2*s*|(m:ℝ)|)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem strict_line : ∃ η, Thermal.Reheat.Strict (line Q) η := by
  obtain ⟨η,hg⟩ := Growth.of_twist hν Current.bounded_twist
  exact ⟨η,hg.strict hν hS hp hQ⟩

theorem line_major : ∃ B > (0:ℝ), ∀ r > (0:ℝ), line Q r ≤ B * (r ^ (-(3/2:ℝ)) + 1) := by
  obtain ⟨η,h⟩ := strict_line hν hS hp hQ
  obtain ⟨c,C,hc,hC,hb⟩ := h.growth
  have h₁ := h.positive 1 one_pos
  refine ⟨(C+1) * line Q 1,by positivity,fun r hr => ?_⟩
  have hw := Real.rpow_nonneg hr.le (-(3/2:ℝ))
  rcases le_total r 1 with hle | hle
  · have hh := (hb r 1 hr hle).2
    have hpow : (1/r) ^ (3/2-η) ≤ r ^ (-(3/2:ℝ)) := by
      rw [one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr hle (by linarith only [h.gap])
    calc
      _ ≤ C * r ^ (-(3/2:ℝ)) * line Q 1 :=
        hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) h₁.le)
      _ ≤ _ := by
        have hu := mul_nonneg hw h₁.le
        have hv := mul_nonneg hC.le h₁.le
        linarith only [hu,hv,h₁]
  · have hh := (line_order hν hS hp hQ one_pos hle).2
    have hu := mul_nonneg hw h₁.le
    have hv := mul_nonneg hC.le h₁.le
    have hx := mul_nonneg hC.le hu
    linarith only [hh,hu,hv,hx]

theorem tail_term_nonneg {s : ℝ} (hs : 0 < s) (m : ℤ) :
    0 ≤ if m = 0 then (0:ℝ) else line Q (2*s*|(m:ℝ)|) := by
  split_ifs with hm
  · exact le_rfl
  · have : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact (line_order hν hS hp hQ (show 0 < 2*s*|(m:ℝ)| by positivity) le_rfl).1

theorem tail_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ tail Q s :=
  tsum_nonneg (tail_term_nonneg hν hS hp hQ hs)

private theorem tail_term : ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ s > (0:ℝ), ∀ m : ℤ,
    (if m = 0 then 0 else line Q (2*s*|(m:ℝ)|)) ≤ C * line Q (2*s) * |(m:ℝ)| ^ (-(1+η)) := by
  obtain ⟨η,h⟩ := strict_line hν hS hp hQ
  obtain ⟨c,C,hc,_,hb⟩ := h.growth
  refine ⟨η,h.gap,c⁻¹,inv_pos.mpr hc,fun s hs m => ?_⟩
  have hs' : 0 < 2*s := mul_pos two_pos hs
  have hl := h.positive _ hs'
  split_ifs with hm
  · positivity
  have hm' : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hm₀ : 0 < |(m:ℝ)| := one_pos.trans_le hm'
  have hh := (hb (2*s) (2*s*|(m:ℝ)|) hs' (le_mul_of_one_le_right hs'.le hm')).1
  rw [mul_div_cancel_left₀ _ hs'.ne'] at hh
  rw [Real.rpow_neg hm₀.le]
  have hq := Real.rpow_pos_of_pos hm₀ (1+η)
  rw [show c⁻¹ * line Q (2*s) * (|(m:ℝ)| ^ (1+η))⁻¹ =
    line Q (2*s) / (c * |(m:ℝ)| ^ (1+η)) by field_simp]
  exact (le_div_iff₀ (mul_pos hc hq)).mpr ((mul_comm _ _).trans_le hh)

theorem tail_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℤ => if m = 0 then (0:ℝ) else line Q (2*s*|(m:ℝ)|)) := by
  obtain ⟨η,hη,C,_,hb⟩ := tail_term hν hS hp hQ
  exact Summable.of_nonneg_of_le (tail_term_nonneg hν hS hp hQ hs) (hb s hs)
    ((Real.summable_abs_int_rpow (show 1 < 1+η by linarith only [hη])).mul_left _)

/-- The total covariance grows at most like an inverse square at short times. -/
theorem tail_bound : ∃ C ≥ (0:ℝ), ∀ s : ℝ, 0 < s → s ≤ 1 → tail Q s ≤ C * s ^ (-(2:ℝ)) := by
  obtain ⟨η,hη,C,hC,hb⟩ := tail_term hν hS hp hQ
  obtain ⟨B,hB,hB'⟩ := line_major hν hS hp hQ
  have hz := Real.summable_abs_int_rpow (show 1 < 1+η by linarith only [hη])
  let Z := ∑' m : ℤ, |(m:ℝ)| ^ (-(1+η))
  have hZ : 0 ≤ Z := tsum_nonneg fun m => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨C*(2*B)*Z,by positivity,fun s hs hs' => ?_⟩
  have h₁ : line Q (2*s) ≤ 2*B*s^(-(2:ℝ)) := by
    have hu : (2*s) ^ (-(3/2:ℝ)) ≤ s ^ (-(2:ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos hs (by linarith only [hs]) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_ge hs hs' (by norm_num))
    have hv : 1 ≤ s ^ (-(2:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (by norm_num)
    refine (hB' _ (mul_pos two_pos hs)).trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hu hv) hB.le
    linarith only [this]
  calc
    _ ≤ ∑' m : ℤ, C * line Q (2*s) * |(m:ℝ)| ^ (-(1+η)) :=
      (tail_summable hν hS hp hQ hs).tsum_le_tsum (hb s hs) (hz.mul_left _)
    _ = C * line Q (2*s) * Z := tsum_mul_left
    _ ≤ C * (2*B*s^(-(2:ℝ))) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC.le) hZ
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
