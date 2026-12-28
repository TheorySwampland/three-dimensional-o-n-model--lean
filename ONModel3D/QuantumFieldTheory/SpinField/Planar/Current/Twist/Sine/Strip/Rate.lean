module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Scale

/-! On the weak-field interval, an admissible exponential rate is
at least a constant times the work divided by the box radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open Current.Field (work magnet magnet_pos work_pos)
open Row (factor volume cost cost_pos rate rate_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hs : Row.SingleRoot ν) :
    ∃ L : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ, 1 ≤ t → ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν t) → work t h ≤ 1 →
      Summable (weighted h (rate L (1 + (work t h)⁻¹) / t)) := by
  obtain ⟨L,K,hK,hentry⟩ := hs
  obtain ⟨a,ha,hw⟩ := Visit.weak L hK
  let δ := min 1 (2 * cost (L+2))⁻¹
  have hc := cost_pos (L+2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * cost (L+2) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le).trans_eq ?_
    field_simp
  refine ⟨L+2,a * Real.sqrt δ,by positivity,fun t ht h hh hm hg => ?_⟩
  have hp := magnet_pos hh
  have hu := boxDensity_pos hν ht
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hu' : δ * boxDensity ν t ≤ boxDensity ν t :=
    mul_le_of_le_one_left hu.le (min_le_left ..)
  rw [mul_assoc,← Real.sqrt_mul hd.le] at hm
  obtain ⟨hm',hv⟩ := hw _ _ (mul_pos hd hu) hp hm
  have h₁ := (Visit.entry_parameters hν hK ht hh
    (hv.trans (mul_le_mul_of_nonneg_left hu' (Visit.error_pos _).le))).1
  have h₂ := hv.trans (mul_le_of_le_one_left (mul_pos hd hu).le (Visit.error_le L))
  rw [boxDensity,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc _ (volume L)] at h₂
  have hx := hentry t ht h hh (2 * magnet h) (by positivity) (hm'.trans hu')
  have hq := work_pos ht hh
  suffices H : Summable (weighted h (rate (L+2) (1 + (work t h)⁻¹) / t)) ∧
      h * (∑' x, weighted h (rate (L+2) (1 + (work t h)⁻¹) / t) x) ≤ 3 * magnet h from H.1
  apply Row.of_local hh ht (by positivity) hd.le hd'
  filter_upwards [hx,(Row.magnet_limit hh).eventually
    (gt_mem_nhds (show magnet h < 2 * magnet h by linarith))] with P hP hv
  refine Row.single.to_local hh ht (by positivity) hv.le ?_ hK.le (boxSum_pos hν t)
    (by positivity) hd.le h₁ h₂ (hP hv.le)
  unfold work at hg
  linarith only [hg]

theorem scale (L : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℕ, 1 ≤ t → ∀ q : ℝ, 0 < q → q ≤ 1 →
      ∃ R : ℕ, t ≤ R ∧ q * (R / (t : ℝ)) ≤ D ∧ 64 ≤ rate L (1 + q⁻¹) / t * R := by
  let c := 12 * Real.exp 2 * cost L
  let H := 1 + 3*c
  have hc : 0 < c := by have := cost_pos L; unfold c; positivity
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  refine ⟨64 * H + 1,by linarith,fun t ht q hq hq' => ?_⟩
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht' : 0 < (t:ℝ) := by positivity
  have hr : q / H ≤ rate L (1 + q⁻¹) := by
    refine le_min (div_le_one_of_le₀ (hq'.trans hH) hH'.le) ?_
    change q / H ≤ (c * (1 + (1 + q⁻¹)))⁻¹
    rw [← one_div,div_le_div_iff₀ hH' (by positivity),one_mul]
    have he : q * (c * (1 + (1 + q⁻¹))) = 2 * c * q + c := by field_simp; ring
    rw [he]
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hq' hc.le]
  let R : ℕ := ⌈64 * H * t / q⌉₊
  have hlow : 64 * H * t ≤ (R:ℝ) * q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hhigh : (R:ℝ) < 64 * H * t / q + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨R,?_,?_,?_⟩
  · have hv : (t:ℝ) ≤ R := by
      linarith only [hlow,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) R) hq',
        mul_le_mul_of_nonneg_right hH ht'.le,ht']
    exact_mod_cast hv
  · rw [← mul_div_assoc,div_le_iff₀ ht']
    have hv := mul_lt_mul_of_pos_right hhigh hq
    rw [add_mul,div_mul_cancel₀ _ hq.ne'] at hv
    linarith only [hv,hq',ht₁]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr ht'.le)
      (Nat.cast_nonneg R))
    rw [div_mul_eq_mul_div,le_div_iff₀ ht',div_mul_eq_mul_div,le_div_iff₀ hH']
    linarith only [hlow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
