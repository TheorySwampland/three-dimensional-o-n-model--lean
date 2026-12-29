module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Seam
import Mathlib.Topology.ContinuousMap.Compact
import UniqueCFT.Analysis.Modular.Gaussian.Morera
import Mathlib.Tactic

/-! Bounds, linearity, and holomorphic dependence for the corner arc mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory Metric Set

theorem arcMean_bound {f : ℂ → ℂ} {θ ψ B : ℝ} (hθ : θ ≤ ψ) (_hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc θ ψ, ‖f (Complex.exp ((t:ℂ)*Complex.I))‖ ≤ B) :
    ‖arcMean f θ ψ‖ ≤ (ψ-θ)/(2*Real.pi)*B := by
  have hi : ‖∫ t : ℝ in θ..ψ, f (Complex.exp ((t:ℂ)*Complex.I))‖ ≤ B*(ψ-θ) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hθ)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hf t (by simpa only [uIcc_of_le hθ] using uIoc_subset_uIcc ht))
  have hn : ‖(2*(Real.pi:ℂ))‖ = 2*Real.pi := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos]
    positivity
  rw [arcMean,norm_div,hn]
  calc
    _ ≤ B*(ψ-θ)/(2*Real.pi) := div_le_div_of_nonneg_right hi (by positivity)
    _ = _ := by ring

private abbrev Disc := ↥(closedBall (0:ℂ) 1)

private instance : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private def point (t : ℝ) : Disc :=
  ⟨Complex.exp ((t:ℂ)*Complex.I),by
    rw [mem_closedBall,dist_zero_right,Complex.norm_exp_ofReal_mul_I]⟩

private theorem point_continuous : Continuous point := by
  have hc : Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) := by fun_prop
  exact hc.subtype_mk (fun t => (point t).property)

private theorem trace_continuous {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous (fun t : ℝ => f (Complex.exp ((t:ℂ)*Complex.I))) :=
  hf.comp_continuous (by fun_prop) fun t => (point t).property

theorem arcMean_sub {f g : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) (θ ψ : ℝ) :
    arcMean (fun z => f z-g z) θ ψ = arcMean f θ ψ - arcMean g θ ψ := by
  rw [arcMean,arcMean,arcMean,intervalIntegral.integral_sub
    ((trace_continuous hf).intervalIntegrable _ _) ((trace_continuous hg).intervalIntegrable _ _),sub_div]

private def integrateArc (θ ψ : ℝ) : C(Disc, ℂ) →L[ℂ] ℂ := by
  let T : C(Disc, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∫ t : ℝ in θ..ψ, p (point t)
      map_add' := fun p q => intervalIntegral.integral_add
        ((p.continuous.comp point_continuous).intervalIntegrable _ _)
        ((q.continuous.comp point_continuous).intervalIntegrable _ _)
      map_smul' := fun c p => intervalIntegral.integral_smul c (fun t => p (point t)) }
  refine T.mkContinuous |ψ-θ| fun p => ?_
  change ‖∫ t : ℝ in θ..ψ, p (point t)‖ ≤ |ψ-θ| * ‖p‖
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t _ => ContinuousMap.norm_coe_le_norm p (point t))

theorem arcMean_entire {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0:ℂ) 1, Differentiable ℂ (fun s => f s z)) (θ ψ : ℝ) :
    Differentiable ℂ (fun s => arcMean (f s) θ ψ) := by
  have hc : Continuous (fun p : ℂ × Disc => f p.1 p.2.val) :=
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      (fun p => ⟨mem_univ p.1,p.2.property⟩)
  let F : ℂ → C(Disc, ℂ) := fun s =>
    ⟨fun z => f s z.val,hc.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F hc
  have hFD : Differentiable ℂ F := by
    refine UniqueCFT.Modular.differentiable_of_separating
      (fun z : Disc => (ContinuousMap.evalCLM ℂ z : C(Disc, ℂ) →L[ℂ] ℂ))
      (fun p q h => ContinuousMap.ext h) hF ?_
    intro z
    exact hd z.val z.property
  exact ((integrateArc θ ψ).differentiable.comp hFD).div_const (2*(Real.pi:ℂ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
