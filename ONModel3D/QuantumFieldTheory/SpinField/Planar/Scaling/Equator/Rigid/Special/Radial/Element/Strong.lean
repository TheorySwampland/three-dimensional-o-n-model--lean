module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.ProductLimit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Weak
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply.Strong
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Ring

/-! Convergence in measure of the individual readings, together with convergence
of the doubled moment, gives strong convergence of the complex word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Filter MeasureTheory
open Axis.Margin.PlaneWord (extract)
open Equator.Quiet.Level (uniform_weight)
open Planar.Recovery.Plane.Sheet (integral_square)
open scoped Topology ENNReal InnerProductSpace

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι]

omit [IsFiniteMeasure μ] [Fintype ι] in
theorem norm_from_reading {v : Lp ℂ 2 μ} {F : Ω → ℝ}
    (h : ⇑v =ᵐ[μ] fun w => (F w : ℂ)) : ‖v‖^2 = ∫ w, F w ^ 2 ∂μ := by
  rw [← integral_square]
  refine integral_congr_ae (h.mono fun w hw => ?_)
  dsimp only at hw ⊢
  rw [hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [IsFiniteMeasure μ] [Fintype ι] in
private theorem pair_from_reading {v : Lp ℂ 2 μ} {F : Ω → ℝ}
    (h : ⇑v =ᵐ[μ] fun w => (F w : ℂ)) (u : Lp ℂ 2 μ) :
    ⟪u,v⟫_ℂ = ∫ w, (F • star ⇑u) w ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (h.mono fun w hw => ?_)
  dsimp only at hw ⊢
  rw [RCLike.inner_apply, hw]
  exact (show F w • star (u w) = (F w : ℂ) * star (u w) from Complex.real_smul).symm

theorem strong_product {f : ℕ → ι → Ω → ℝ} {g : ι → Ω → ℝ}
    (hm : ∀ n i, AEStronglyMeasurable (f n i) μ)
    (h : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i))
    {u : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hu : ∀ n, ⇑(u n) =ᵐ[μ] fun w => ((∏ i, f n i w : ℝ) : ℂ))
    (hv : ⇑v =ᵐ[μ] fun w => ((∏ i, g i w : ℝ) : ℂ))
    (he : Tendsto (fun n => ∫ w, (∏ i, f n i w)^2 ∂μ) atTop (𝓝 (∫ w, (∏ i, g i w)^2 ∂μ))) :
    Tendsto u atTop (𝓝 v) := by
  let F (n : ℕ) (w : Ω) := ∏ i, f n i w
  let G (w : Ω) := ∏ i, g i w
  have hq : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    simp_rw [norm_from_reading (hu _), norm_from_reading hv]
    exact he
  have hn : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖v‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hq.sqrt
  obtain ⟨R, hR⟩ := hn.bddAbove_range
  let C := ENNReal.ofReal (max 1 R)
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))).ne'
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    rw [show F n = ∏ i, f n i from funext fun w => (Finset.prod_apply w _ _).symm]
    exact Finset.aestronglyMeasurable_prod _ fun i _ => hm n i
  have hb (n : ℕ) : eLpNorm (F n) 2 μ ≤ C := by
    refine (eLpNorm_mono_ae (g := ⇑(u n)) (hF n) ?_).trans ?_
    · filter_upwards [hu n] with w hw
      rw [hw, Complex.norm_real]
    · rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hR (Set.mem_range_self n)).trans (le_max_right _ _))
  have hp : Tendsto (fun n => ⟪v,u n⟫_ℂ) atTop (𝓝 ⟪v,v⟫_ℂ) := by
    refine tendsto_of_subseq_tendsto fun a ha => ?_
    obtain ⟨b, _, h₁⟩ := extract (fun i => (h i).comp ha) (Finset.univ : Finset ι)
    have h₂ : ∀ᵐ w ∂μ, Tendsto (fun n => F (a (b n)) w) atTop (𝓝 (G w)) :=
      h₁.mono fun _ hw => tendsto_finsetProd _ fun i hi => hw i hi
    have hG := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hF (a (b n))) h₂
    have hg : MemLp G 2 μ := memLp_iff.mpr ((Lp.eLpNorm_le_of_ae_tendsto
      (.of_forall fun n => hb (a (b n))) (fun n => hF (a (b n))) hG h₂).trans_lt ENNReal.ofReal_lt_top)
    have hi (n : ℕ) : MemLp (F (a (b n)) • star ⇑v) 1 μ :=
      (show MemLp (F (a (b n))) 2 μ from (hb _).trans_lt ENNReal.ofReal_lt_top).smul (Lp.memLp v).star
    have hlim := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hi n).aestronglyMeasurable) (hg.smul (Lp.memLp v).star)
      (uniform_weight (Lp.memLp v).star hC ENNReal.ofReal_ne_top (fun n => hb (a (b n))))
      (h₂.mono fun w hw => hw.smul_const (star (v w)))
    refine ⟨b, ?_⟩
    simp only [pair_from_reading (hu _) v, pair_from_reading hv v]
    exact tendsto_integral_of_L1' _ (.of_forall fun n => (hi n).integrable le_rfl) hlim
  have hsq : Tendsto (fun n => ‖v - u n‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ)]
    have hrel := (tendsto_const_nhds (x := ‖v‖^2)).sub
      ((Complex.continuous_re.continuousAt.tendsto.comp hp).const_mul 2)
    have hz : ‖v‖^2 - 2 * (⟪v,v⟫_ℂ).re + ‖v‖^2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (⟪v,v⟫_ℂ).re - 2 * (⟪v,v⟫_ℂ).re + (⟪v,v⟫_ℂ).re = 0
      ring
    rw [← hz]
    exact hrel.add hq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev v] using hsq.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
