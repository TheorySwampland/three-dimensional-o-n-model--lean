module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpectralSector
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! The spectral leg of a product bump is the strong integral of translates of its spatial trace. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Critical MeasureTheory Filter Margin
open Critical.Rotation (EnergyPoint Plane)
open Turn (Event origin)
open scoped Topology ContDiff ComplexConjugate InnerProductSpace

variable {σ : Measure EnergyPoint}

theorem Trace.shift_continuous (X : Lp ℂ 2 σ) : Continuous (fun p : Event => Trace.shift p X) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let f (p : Event) (z : EnergyPoint) := Boost.wave (origin p z) * X z
  have ha (p : Event) : ⇑(Trace.shift p X - Trace.shift a X) =ᵐ[σ] fun z => f p z - f a z :=
    (Lp.coeFn_sub _ _).trans ((Trace.shift_apply p X).sub (Trace.shift_apply a X))
  have he (p : Event) : dist (Trace.shift p X) (Trace.shift a X) =
      Real.sqrt (∫ z, ‖f p z - f a z‖^2 ∂σ) := by
    rw [dist_eq_norm,norm_eq_sqrt_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner ..)]
    refine congrArg Real.sqrt (integral_congr_ae ?_)
    filter_upwards [ha p] with z hz
    rw [hz,← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hb (p : Event) (z : EnergyPoint) : ‖f p z‖ = ‖X z‖ := by
    change ‖Boost.wave (origin p z) * X z‖ = _
    rw [norm_mul,Boost.unit,one_mul]
  have hlim : Tendsto (fun p => ∫ z, ‖f p z - f a z‖ ^ 2 ∂σ) (𝓝 a) (𝓝 0) := by
    rw [← integral_zero (μ := σ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => (2 : ℝ)^2 * ‖X z‖^2)
      (.of_forall fun p => (((Lp.aestronglyMeasurable _).congr (ha p)).norm).pow 2)
      (.of_forall fun p => .of_forall fun z => ?_)
      (((Lp.memLp X).norm.integrable_sq).const_mul _) (.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,two_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans_eq (by rw [hb,hb])) _
    · have hf : Continuous (fun p => f p z) := by
        unfold f origin Boost.wave
        fun_prop
      simpa only [sub_self,norm_zero,zero_pow two_ne_zero] using ((hf.tendsto a).sub_const (f a z)).norm.pow 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [he]
  simpa only [Real.sqrt_zero] using hlim.sqrt

namespace Probe.Letter

private theorem windowOf_eq (b : Letter) :
    windowOf b.test = fun p : Event => b.temporal p.1 * b.spatial p.2 := by
  funext p
  change b.test (Reading.event.symm p) = _
  rw [b.test_apply,Reading.event.apply_symm_apply]
  rw [show Reading.event.symm p 0 = p.1 from by
    simpa only [Reading.event_apply] using congrArg Prod.fst (Reading.event.apply_symm_apply p)]

theorem read_temporal (b : Letter) (z : EnergyPoint) :
    Reading.read (windowOf b.test) z =
      ∫ s : ℝ, (b.temporal s : ℂ) * Trace.symbol b.level (s,b.point.2) z := by
  have ht : Integrable b.temporal := b.temporal_smooth.continuous.integrable_of_hasCompactSupport b.temporal_compact
  have hx : Integrable b.spatial := b.spatial_smooth.continuous.integrable_of_hasCompactSupport b.spatial_compact
  rw [Reading.read,Measure.volume_eq_prod,integral_prod]
  · apply integral_congr_ae
    refine .of_forall fun s => ?_
    have he (x : Plane) : origin (s,x) z = s*z.1 + origin (0,x) z := by
      simp only [origin,zero_mul,zero_add,add_assoc]
    calc
      (∫ x : Plane, Reading.source (windowOf b.test) z (s,x)) =
          (b.temporal s : ℂ) * Boost.wave (s*z.1) *
            ∫ x : Plane, (b.spatial x : ℂ) * Boost.wave (origin (0,x) z) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        change ((windowOf b.test (s,x) : ℝ) : ℂ) * Boost.wave (origin (s,x) z) = _
        rw [windowOf_eq]
        change ((b.temporal s * b.spatial x : ℝ) : ℂ) * Boost.wave (origin (s,x) z) = _
        rw [Complex.ofReal_mul,he,Boost.wave_add]
        ac_rfl
      _ = (b.temporal s : ℂ) * Trace.symbol b.level (s,b.point.2) z := by
        rw [show b.spatial = Trace.bump b.level b.point.2 from rfl,Trace.symbol_space]
        simp only [Trace.symbol,he b.point.2,Boost.wave_add,← mul_assoc]
  · change Integrable (fun p : Event => ((windowOf b.test p : ℝ) : ℂ) * Boost.wave (origin p z))
      ((volume : Measure ℝ).prod volume)
    rw [windowOf_eq]
    have hg := Boost.wave_integrable (ht.ofReal.mul_prod hx.ofReal) (by
      unfold origin
      fun_prop : Measurable (fun p : Event => origin p z))
    refine hg.congr (.of_forall fun p => ?_)
    change (b.temporal p.1 : ℂ) * (b.spatial p.2 : ℂ) * Boost.wave (origin p z) =
      ((b.temporal p.1 * b.spatial p.2 : ℝ) : ℂ) * Boost.wave (origin p z)
    rw [Complex.ofReal_mul]

/-- No marginal bound on the spectrum is needed once the spatial symbol has an L² representative. -/
theorem spectralLeg_average [SigmaFinite σ] (b : Letter)
    (X : Lp ℂ 2 σ) (hX : ⇑X =ᵐ[σ] spatialFactor b.level) :
    Integrable (fun s : ℝ => b.temporal s • Trace.shift (s,b.point.2) X) ∧
    spectralLeg σ b.test = ∫ s : ℝ, b.temporal s • Trace.shift (s,b.point.2) X := by
  let F (s : ℝ) := b.temporal s • Trace.shift (s,b.point.2) X
  have hC : Continuous F := b.temporal_smooth.continuous.smul
    ((Trace.shift_continuous X).comp (continuous_id.prodMk continuous_const))
  have hi : Integrable F := hC.integrable_of_hasCompactSupport (b.temporal_compact.smul_right
    (f' := fun s : ℝ => Trace.shift (s,b.point.2) X))
  let B := ∫ s, ‖b.temporal s‖
  have ht : Integrable b.temporal := b.temporal_smooth.continuous.integrable_of_hasCompactSupport b.temporal_compact
  have hw : windowOf b.test = fun p : Event => b.temporal p.1 * b.spatial p.2 := windowOf_eq b
  have hRead : Continuous (Reading.read (windowOf b.test)) := by
    rw [hw]
    exact Reading.read_continuous
      ((b.temporal_smooth.continuous.comp continuous_fst).mul (b.spatial_smooth.continuous.comp continuous_snd))
      ((b.temporal_compact.prod b.spatial_compact).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))))
  have hMem : MemLp (Reading.read (windowOf b.test)) 2 σ := by
    refine ((Lp.memLp X).norm.const_mul B).mono' hRead.aestronglyMeasurable ?_
    filter_upwards [hX] with z hz
    rw [read_temporal]
    refine (norm_integral_le_of_norm_le (ht.norm.mul_const ‖X z‖) (.of_forall fun s => ?_)).trans_eq ?_
    · rw [norm_mul,Complex.norm_real,Trace.symbol,norm_mul,Boost.unit,one_mul,← hz]
    · simp only [integral_mul_const,B]
  refine ⟨hi,?_⟩
  apply ext_inner_left ℂ
  intro y
  rw [L2.inner_def,← integral_inner hi]
  let g (s : ℝ) (z : EnergyPoint) := (b.temporal s : ℂ) * (X z * conj (y z)) *
    Boost.wave (origin (s,b.point.2) z)
  have hxy : Integrable (fun z => X z * conj (y z)) σ := by
    simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℂ) y X
  have hg : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod σ) :=
    Boost.wave_integrable (ht.ofReal.mul_prod hxy) (by
      unfold origin
      fun_prop :
      Measurable (fun p : ℝ × EnergyPoint => origin (p.1,b.point.2) p.2))
  calc
    _ = ∫ z, (∫ s, g s z) ∂σ := by
      apply integral_congr_ae
      filter_upwards [spectralLeg_apply hMem,hX] with z hR hz
      rw [hR,RCLike.inner_apply,read_temporal,← integral_mul_const]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [g,Trace.symbol,← hz]
      ac_rfl
    _ = ∫ s, ∫ z, g s z ∂σ := (integral_integral_swap hg).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun s => ?_)
      change (∫ z, g s z ∂σ) = ⟪y,F s⟫_ℂ
      rw [show F s = (b.temporal s : ℂ) • Trace.shift (s,b.point.2) X from rfl,inner_smul_right,
        L2.inner_def,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Trace.shift_apply (s,b.point.2) X] with z hz
      simp only [g,RCLike.inner_apply,hz]
      ac_rfl

end Probe.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
end
