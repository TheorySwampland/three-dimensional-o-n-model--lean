module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Flag

/-! Clip the ratio of the outer marginal and the shared
denominator. A cutoff is needed only in the remote factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {B : Set Site} {X Y : Reading} {a c t : ℝ}

def ratio (t : ℝ) (X Y : Reading) (σ : Spin) := min t (X σ / Y σ) / t

theorem ratio_valid (ht : 0 < t) (hx : Valid X) (hy : Valid Y) :
    Valid (ratio t X Y) :=
  ⟨(measurable_const.min (hx.1.div hy.1)).div_const _,fun σ =>
    ⟨div_nonneg (le_min ht.le (div_nonneg (hx.2 σ).1 (hy.2 σ).1)) ht.le,
      (div_le_one ht).mpr (min_le_left ..)⟩⟩

theorem ratio_on (t : ℝ) (hx : DependsOn X B) (hy : DependsOn Y B) :
    DependsOn (ratio t X Y) B :=
  fun _ _ h => congrArg₂ (fun x y => min t (x/y) / t) (hx h) (hy h)

theorem ratio_error (a : ℝ) (hc : 0 < c) (ht : 0 < t) (hx : Valid X)
    (hy : Valid Y) (σ : Spin) {u : ℝ} (hu : 0 ≤ u) (hd : u ≤ Y σ) :
    |X σ * (u / Y σ) - t * (ratio t X Y σ * u)| ≤
      X σ * below a c Y σ + X σ * above (a*t) c X σ := by
  have hl := (below_valid a c hy).2 σ
  have hr := (above_valid (a*t) c hx).2 σ
  have hp := (hx.2 σ).1
  rw [ratio,← mul_assoc,mul_div_cancel₀ _ ht.ne',← mul_div_assoc,
    mul_comm (X σ) u,mul_div_assoc,mul_comm u]
  rcases le_or_gt (X σ/Y σ) t with h | h
  · rw [min_eq_right h,sub_self,abs_zero]
    exact add_nonneg (mul_nonneg hp hl.1) (mul_nonneg hp hr.1)
  have hh : 0 < Y σ := by
    by_contra! h'
    rw [le_antisymm h' (hy.2 σ).1,div_zero] at h
    exact h.not_ge ht.le
  rw [min_eq_left h.le,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right h.le hu))]
  have hv : X σ / Y σ * u ≤ X σ :=
    (mul_le_mul_of_nonneg_left hd (div_nonneg hp hh.le)).trans_eq (div_mul_cancel₀ _ hh.ne')
  refine (sub_le_self _ (mul_nonneg ht.le hu)).trans (hv.trans ?_)
  by_cases hs : c * Y σ < a
  · have he : below a c Y σ = 1 := by simp [below,Set.indicator,hs]
    rw [he,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hp hr.1)
  have hf : a*t < c*X σ := by
    have he := mul_lt_mul_of_pos_left ((lt_div_iff₀ hh).mp h) hc
    exact (mul_le_mul_of_nonneg_right (le_of_not_gt hs) ht.le).trans_lt
      (by rwa [mul_assoc,mul_comm (Y σ)])
  have he : above (a*t) c X σ = 1 := by simp [above,Set.indicator,hf]
  rw [he,mul_one]
  exact le_add_of_nonneg_left (mul_nonneg hp hl.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
