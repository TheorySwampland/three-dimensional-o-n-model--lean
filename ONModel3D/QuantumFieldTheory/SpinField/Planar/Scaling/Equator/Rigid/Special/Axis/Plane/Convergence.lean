module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Sqrt

/-! Passing from complex scalar estimates to vector convergence in a
positive frequency space. Representatives may be chosen separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {μ : Measure ℝ}

theorem square {X : Lp ℂ 2 μ} {f : ℝ → ℂ} (hX : ⇑X =ᵐ[μ] f) :
    ‖X‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have he : (↑(‖X‖ ^ 2) : ℂ) = ⟪X,X⟫_ℂ := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  rw [he,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hX] with x hx
  rw [hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Lp ℂ 2 μ} {Y : Lp ℂ 2 μ} {f : ι → ℝ → ℂ} {g : ℝ → ℂ}
    (hX : ∀ᶠ i in l, ⇑(X i) =ᵐ[μ] f i) (hY : ⇑Y =ᵐ[μ] g)
    {B : ℝ → ℝ} (hB : Integrable B μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x - g x‖ ^ 2 ≤ B x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto X l (𝓝 Y) := by
  have he : ∀ᶠ i in l, ⇑(X i - Y) =ᵐ[μ] fun x => f i x - g x := by
    filter_upwards [hX] with i hi
    exact (Lp.coeFn_sub ..).trans (hi.sub hY)
  have hd : Tendsto (fun i => ∫ x, ‖f i x - g x‖ ^ 2 ∂μ) l (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · filter_upwards [he] with i hi
      exact (((Lp.aestronglyMeasurable (X i - Y)).congr hi).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    · filter_upwards [hb] with i hi
      exact hi.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx
    filter_upwards [ht] with x hx
    simpa only [sub_self,norm_zero,zero_pow two_ne_zero] using (hx.sub_const (g x)).norm.pow 2
  rw [integral_zero] at hd
  have hu : Tendsto (fun i => ‖X i - Y‖ ^ 2) l (𝓝 0) :=
    hd.congr' (he.mono fun _ hi => (square hi).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (show Tendsto (fun i => Real.sqrt (‖X i - Y‖ ^ 2)) l (𝓝 (Real.sqrt 0)) from hu.sqrt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
