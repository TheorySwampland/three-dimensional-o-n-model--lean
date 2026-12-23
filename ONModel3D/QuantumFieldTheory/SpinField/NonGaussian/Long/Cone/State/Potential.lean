module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Compare

/-! The continuous cone potential used for the survival estimate, a plateau for the terminal vertices and the smoothing of a finite measure by that plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation Threshold
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α r s t B : ℝ} {v : ℕ → ℕ}
  {e x y z : Space} {U : Space → ℝ} {h : Measure Space}

def ramp (t : ℝ) : ℝ := max 0 (min t 1)

theorem ramp_mem (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩

theorem ramp_zero (h : t ≤ 0) : ramp t = 0 := max_eq_left ((min_le_left ..).trans h)
theorem ramp_one (h : 1 ≤ t) : ramp t = 1 := by rw [ramp,min_eq_right h,max_eq_right zero_le_one]

@[fun_prop] theorem continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_id.min continuous_const)

theorem ramp_lipschitz : LipschitzWith 1 ramp :=
  (LipschitzWith.id.min_const 1).const_max 0

theorem prod_le_one (hs : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) : s * t ≤ 1 :=
  (mul_le_mul_of_nonneg_right hs ht).trans ((one_mul t).trans_le ht')

def shape (r B : ℝ) (e z : Space) : ℝ :=
  ramp (‖z‖/r-1) * ramp (2-‖z‖) * ramp (B*⟪e,z⟫_ℝ/max r ‖z‖-1)

theorem shape_mem (r B : ℝ) (e z : Space) : 0 ≤ shape r B e z ∧ shape r B e z ≤ 1 := by
  have h₁ := ramp_mem (‖z‖/r-1)
  have h₂ := ramp_mem (2-‖z‖)
  have h₃ := ramp_mem (B*⟪e,z⟫_ℝ/max r ‖z‖-1)
  exact ⟨mul_nonneg (mul_nonneg h₁.1 h₂.1) h₃.1,
    prod_le_one (prod_le_one h₁.2 h₂.1 h₂.2) h₃.1 h₃.2⟩

theorem continuous_shape (hr : 0 < r) (B : ℝ) (e : Space) : Continuous (shape r B e) := by
  have hm : ∀ z : Space, max r ‖z‖ ≠ 0 := fun z => (hr.trans_le (le_max_left ..)).ne'
  unfold shape
  fun_prop (disch := exact hm _)

theorem shape_inner (hr : 0 < r) (h : ‖z‖ ≤ r) : shape r B e z = 0 := by
  rw [shape,ramp_zero (by rw [sub_nonpos,div_le_one hr]; exact h),zero_mul,zero_mul]

theorem shape_outer (h : 2 ≤ ‖z‖) : shape r B e z = 0 := by
  rw [shape,ramp_zero (t := 2-‖z‖) (by linarith),mul_zero,zero_mul]

theorem shape_one (hr : 0 < r) (hB : 0 < B) (h : 2*r ≤ ‖z‖) (h' : ‖z‖ ≤ 1)
    (he : 2*‖z‖/B ≤ ⟪e,z⟫_ℝ) : shape r B e z = 1 := by
  have hz : 0 < ‖z‖ := by linarith
  rw [shape,ramp_one,ramp_one (by linarith),ramp_one,one_mul,one_mul]
  · rw [max_eq_right (by linarith),le_sub_iff_add_le,le_div_iff₀ hz]
    rw [div_le_iff₀ hB] at he
    linarith only [he]
  rw [le_sub_iff_add_le,le_div_iff₀ hr]
  linarith only [h]

theorem shape_support (hr : 0 < r) (hB : 0 < B) (h : shape r B e z ≠ 0) :
    r < ‖z‖ ∧ ‖z‖ < 2 ∧ ‖z‖/B < ⟪e,z⟫_ℝ := by
  have hi : r < ‖z‖ := by
    by_contra! hn
    exact h (shape_inner hr hn)
  refine ⟨hi,?_,?_⟩
  · by_contra! hn
    exact h (shape_outer hn)
  by_contra! hn
  apply h
  rw [shape,ramp_zero (t := B*⟪e,z⟫_ℝ/max r ‖z‖-1),mul_zero]
  rw [max_eq_right hi.le,sub_nonpos,div_le_one (hr.trans hi)]
  rwa [le_div_iff₀' hB] at hn

/-- The rate in units of the ball mass at the actual distance. -/
def rate (U : Space → ℝ) (r B : ℝ) (e z : Space) : ℝ :=
  B^4/ball U ‖z‖ * shape r B e z

theorem ball_potential (α : ℝ) (g : Point 2 → ℝ) (t : ℝ) :
    ball (potential α g) t = α * ball (lift g) t := by
  rw [ball,ball,← integral_const_mul]
  rfl

theorem green_scale (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) :
    Scale (ball (lift (green ν v))) := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  have hi := green_integrable h hη.le
  refine ⟨fun t ht => ball_pos h hη hη' ht,fun l t hl ht => ?_⟩
  have hp := ball_pos h hη hη' (hl.trans_le ht)
  refine ⟨?_,(div_le_one hp).mpr (ball_mono hg hi ht)⟩
  have hs := ball_scale hg hi ((one_le_div hl).mpr ht) l
  rw [div_mul_cancel₀ _ hl.ne',div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hs
  rw [div_pow,div_le_div_iff₀ (by have := hl.trans_le ht; positivity) hp]
  linarith only [hs]

theorem window_rate (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hr : 0 < r) (B : ℝ) (e : Space) :
    Window (rate (potential α (green ν v)) r B e) 2 := by
  have hs := green_scale h hη hη'
  have hb (z : Space) : 0 ≤ ball (potential α (green ν v)) ‖z‖ := by
    rw [ball_potential]
    exact mul_nonneg hα.le (ball_nonneg (green_yukawa h hη hη').choose_spec _)
  refine ⟨?_,fun z => mul_nonneg (div_nonneg (by positivity) (hb z)) (shape_mem ..).1,
    fun z hz => by rw [rate,shape_outer hz.le,mul_zero]⟩
  have he : rate (potential α (green ν v)) r B e = fun z =>
      B^4/(α * ball (lift (green ν v)) (max r ‖z‖)) * shape r B e z := by
    funext z
    rw [rate,ball_potential]
    rcases le_total ‖z‖ r with hz|hz
    · rw [shape_inner hr hz,mul_zero,mul_zero]
    rw [max_eq_right hz]
  have hm (z : Space) : 0 < max r ‖z‖ := hr.trans_le (le_max_left ..)
  have hc : Continuous fun z : Space => ball (lift (green ν v)) (max r ‖z‖) :=
    hs.continuousOn.comp_continuous (by fun_prop) hm
  rw [he]
  exact (continuous_const.div (continuous_const.mul hc)
    fun z => (mul_pos hα (hs.pos (hm z))).ne').mul (continuous_shape hr B e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
