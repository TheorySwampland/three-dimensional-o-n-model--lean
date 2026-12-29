module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! Compact interior arcs inherit uniform convergence, including the
tangential factor of norm equal to the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter Set
open scoped Real

theorem arc_im {r θ : ℝ} (hr : 0 < r) (ht : θ ∈ Icc 0 π) :
    0 ≤ (circleMap 0 r θ).im := by
  rw [circleMap_zero_im]
  exact mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc ht)

variable {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℂ} {G : ℂ → ℂ} {r a b : ℝ}

theorem uniform (hr : 0 < r) (ha : 0 < a) (hb : b < π) (_hab : a ≤ b)
    (hl : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} → TendstoUniformlyOn f G l K) :
    TendstoUniformlyOn (fun i θ => f i (circleMap 0 r θ))
      (fun θ => G (circleMap 0 r θ)) l (Icc a b) := by
  have hc := (isCompact_Icc (a := a) (b := b)).image (continuous_circleMap 0 r)
  have hs : circleMap 0 r '' Icc a b ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨θ,hθ,rfl⟩
    change 0 < (circleMap 0 r θ).im
    rw [circleMap_zero_im]
    exact mul_pos hr
      (Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hθ.1) (hθ.2.trans_lt hb))
  exact ((hl _ hc hs).comp (circleMap 0 r)).mono (subset_preimage_image _ _)

theorem uniform_mul (hr : 0 < r) (ha : 0 < a) (hb : b < π) (hab : a ≤ b)
    (hl : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} → TendstoUniformlyOn f G l K) :
    TendstoUniformlyOn (fun i θ => f i (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I))
      (fun θ => G (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) l (Icc a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform hr ha hb hab hl)
    (ε/r) (div_pos hε hr)] with i hi θ hθ
  rw [dist_eq_norm, ← sub_mul, norm_mul, norm_mul,Complex.norm_I,mul_one,
    norm_circleMap_zero, abs_of_pos hr, ← dist_eq_norm]
  exact (lt_div_iff₀ hr).mp (hi θ hθ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
