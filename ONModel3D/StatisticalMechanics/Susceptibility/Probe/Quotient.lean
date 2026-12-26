module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Arc
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Integrating the differential inequality for the semicircle. Using
`X = t^2*v` and `Y = t*u` gives the continuous extension at zero directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Arc

def ratio (u v : ℝ → ℝ) (t : ℝ) := u t + t^2 * (v t)^2 / u t

variable {u v X Y : ℝ → ℝ} {t : ℝ}

theorem ratio_eq (hu : ∀ s, 0 < u s) (hx : ∀ s, X s = s^2 * v s)
    (hy : ∀ s, Y s = s * u s) (ht : 0 < t) :
    ratio u v t = (X t ^ 2 + Y t ^ 2) / (t * Y t) := by
  rw [hx, hy, ratio]
  have := hu t
  field_simp
  ring

theorem ratio_slope (hu : ∀ s, 0 < u s) (hx : ∀ s, X s = s^2 * v s)
    (hy : ∀ s, Y s = s * u s) (ht : 0 < t)
    {a b : ℝ} (ha : HasDerivAt X a t) (hb : HasDerivAt Y b t)
    (h : t * (2 * X t * Y t * a + (Y t ^ 2 - X t ^ 2) * b) ≤
      (X t ^ 2 + Y t ^ 2) * Y t) :
    DifferentiableAt ℝ (ratio u v) t ∧ deriv (ratio u v) t ≤ 0 := by
  have hY : 0 < Y t := by rw [hy]; exact mul_pos ht (hu t)
  have hd := ((ha.fun_pow 2).fun_add (hb.fun_pow 2)).fun_div
    ((hasDerivAt_id' t).fun_mul hb) (mul_pos ht hY).ne'
  have hs := hd.congr_of_eventuallyEq (f₁ := ratio u v) (by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact ratio_eq hu hx hy hs)
  refine ⟨hs.differentiableAt, ?_⟩
  rw [hs.deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  norm_num
  linarith only [h]

theorem endpoint (hu : ∀ s, 0 < u s) (cu : Continuous u) (cv : Continuous v)
    (hx : ∀ s, X s = s^2 * v s) (hy : ∀ s, Y s = s * u s)
    (h : ∀ t : ℝ, 0 < t → ∃ a b : ℝ, HasDerivAt X a t ∧ HasDerivAt Y b t ∧
      t * (2 * X t * Y t * a + (Y t ^ 2 - X t ^ 2) * b) ≤ (X t ^ 2 + Y t ^ 2) * Y t) :
    X 1 ^ 2 ≤ Y 1 * u 0 := by
  have hc : Continuous (ratio u v) :=
    cu.add (((continuous_id.pow 2).mul (cv.pow 2)).div cu fun t => (hu t).ne')
  have hs (t : ℝ) (ht : t ∈ interior (Set.Ici (0 : ℝ))) :
      DifferentiableAt ℝ (ratio u v) t ∧ deriv (ratio u v) t ≤ 0 := by
    rw [interior_Ici, Set.mem_Ioi] at ht
    obtain ⟨a,b,ha,hb,hh⟩ := h t ht
    exact ratio_slope hu hx hy ht ha hb hh
  have hm := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hc.continuousOn
    (fun t ht => (hs t ht).1.differentiableWithinAt) fun t ht => (hs t ht).2
  have he := hm (show 0 ∈ Set.Ici (0 : ℝ) from le_rfl) (show (1:ℝ) ∈ Set.Ici 0 from zero_le_one)
    zero_le_one
  have h0 : ratio u v 0 = u 0 := by simp [ratio]
  rw [ratio_eq hu hx hy zero_lt_one, h0, one_mul, div_le_iff₀ (by rw [hy, one_mul]; exact hu _)] at he
  linarith only [he, sq_nonneg (Y 1)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Arc
end
