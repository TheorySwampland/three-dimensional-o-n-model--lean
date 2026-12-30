module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Pull
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong continuity of angular rotation on the ambient space of square
integrable field readings. The countable Hermite coordinates avoid any
metrizability assumption on the strong dual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian OrderedPhase Set
open Recovery.Plane.Embedding (pull factor subspace)
open scoped Topology BoundedContinuousFunction

private abbrev CoordinateSpace := Fin (2:ℕ+).val × ℕ → ℝ

variable {Q : FieldLaw 2}

private theorem continuous_reading {X : ℝ → Lp ℂ 2 Q.toMeasure}
    {F : ℝ → Field 2 → ℂ} (hm : ∀ θ, Measurable (F θ))
    (hc : ∀ w, Continuous fun θ => F θ w) (he : ∀ θ, ⇑(X θ) =ᵐ[Q.toMeasure] F θ)
    {B : ℝ} (hb : ∀ θ w, ‖F θ w‖ ≤ B) : Continuous X := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hd (θ : ℝ) : dist (X θ) (X a) ^ 2 = ∫ w, ‖F θ w - F a w‖^2 ∂Q.toMeasure := by
    rw [dist_eq_norm,← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow]
    change (∫ w, ((‖(X θ-X a) w‖^2 : ℝ) : ℂ) ∂Q.toMeasure).re = _
    rw [integral_complex_ofReal (f := fun w => ‖(X θ-X a) w‖^2),Complex.ofReal_re]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (X θ) (X a),he θ,he a] with w h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have ht : Tendsto (fun θ => dist (X θ) (X a) ^ 2) (𝓝 a) (𝓝 0) := by
    simp_rw [hd]
    rw [← integral_zero (μ := Q.toMeasure) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B+B)^2)
      (.of_forall fun θ => (((hm θ).sub (hm a)).norm.pow_const 2).aestronglyMeasurable)
      (.of_forall fun θ => .of_forall fun w => ?_) (integrable_const _) (.of_forall fun w => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))) 2
    · simpa only [sub_self,norm_zero,zero_pow two_ne_zero] using
        (((hc w).tendsto a).sub_const (F a w)).norm.pow 2
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg dist_nonneg,Real.sqrt_zero] using ht.sqrt)

theorem tilt_pull (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (Y : Lp ℂ 2 Q.toMeasure) : Continuous fun θ => pull (ht θ) Y := by
  let f : Field 2 → CoordinateSpace := fieldCoordinates
  let μ := Q.toMeasure.map f
  have hf : MeasurePreserving f Q.toMeasure μ :=
    ⟨(continuous_fieldCoordinates (N := 2)).measurable,rfl⟩
  have hi := hf.measurable.comap_le
  have hY : Y ∈ subspace Q.toMeasure hi := by
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    exact (congrArg (fun m => AEStronglyMeasurable[m] (⇑Y) Q.toMeasure) coordinates_comap).mp
      (Lp.memLp Y).aestronglyMeasurable
  obtain ⟨W,hZ⟩ := factor hf le_rfl hY
  let Z := W.val
  have hy : pull hf Z = Y := hZ
  let V (p : Lp ℂ 2 μ × ℝ) := pull (ht p.2) (pull hf p.1)
  have hd : DenseRange (BoundedContinuousFunction.toLp 2 μ ℂ :
      (CoordinateSpace →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ) :=
    BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)
  have hv : Continuous V := by
    refine continuous_prod_of_dense_continuous_lipschitzWith V 1 hd ?_
      (fun t => ((pull (ht t)).comp (pull hf)).isometry.lipschitzWith)
    rintro _ ⟨G,rfl⟩
    let X := BoundedContinuousFunction.toLp 2 μ ℂ G
    have he : ⇑(pull hf X) =ᵐ[Q.toMeasure] G ∘ f :=
      (Lp.coeFn_compMeasurePreserving X hf).trans (hf.quasiMeasurePreserving.ae_eq_comp
        (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ G))
    change Continuous (fun t => pull (ht t) (pull hf X))
    exact continuous_reading (Q := Q) (X := fun t => pull (ht t) (pull hf X))
      (F := fun t => (G ∘ f) ∘ tiltField t)
      (fun t => (G.continuous.measurable.comp hf.measurable).comp (tiltField t).measurable)
      (fun w => G.continuous.comp (tilt_coordinates w))
      (fun t => (Lp.coeFn_compMeasurePreserving _ (ht t)).trans
        ((ht t).quasiMeasurePreserving.ae_eq_comp he))
      (B := ‖G‖) (fun _ _ => G.norm_coe_le_norm _)
  rw [← hy]
  have hh := hv.comp (show Continuous (fun t : ℝ => (Z,t)) from continuous_const.prodMk continuous_id)
  exact hh

/-- Strong continuity of the pullback under rotation around the edge. -/
theorem tilt_pull_continuous {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (Y : Lp ℂ 2 Q.toMeasure) :
    Continuous (fun θ => pull (tilt_preserving hν hS hp hQ θ) Y) :=
  tilt_pull (tilt_preserving hν hS hp hQ) Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
