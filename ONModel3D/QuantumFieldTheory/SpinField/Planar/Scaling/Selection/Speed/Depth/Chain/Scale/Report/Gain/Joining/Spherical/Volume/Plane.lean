module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Layer

/-! A Euclidean scale-gap integral is bounded by the layer integral at half the nearest scale. This direction loses no boundary term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

theorem above_measurable (D : ℝ) : Measurable (above D) := by
  have h : Measurable (fun p : ℝ × ℝ => (Ioi p.1).indicator kernel p.2) :=
    (kernel_measurable.comp measurable_snd).indicator
      (show MeasurableSet {p : ℝ × ℝ | p.1 < p.2} from
        measurableSet_lt measurable_fst measurable_snd)
  exact h.lintegral_prod_right'

theorem plane_cover (x : ι → Point 2) (t : ι → ℝ) (hr : 0 < r) :
    balls x t r ⊆ {y | Network.Flow.reach x t y / 2 < r} := by
  intro y hy
  obtain ⟨i,hi,hj⟩ := mem_iUnion.mp hy
  have hc : Network.Flow.reach x t y ≤ max (dist y (center (x i))) (t i) :=
    ciInf_le (Set.finite_range _).bddBelow i
  exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (hc.trans_lt ((max_le (mem_ball.mp hj).le hi).trans_lt (by linarith)))

theorem plane_bound (ht : ∀ i, 0 < t i) (x : ι → Point 2) (D : ℝ) :
    ENNReal.ofReal (3 * Network.Volume.omega x t D) ≤
      ∫⁻ y : Point 2, above D (Network.Flow.reach x t (center y) / 2) := by
  have hm : Measurable fun y => Network.Flow.reach x t y / 2 :=
    Network.Flow.measurable_reach.div_const _
  have he := (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp
    ((above_measurable D).comp hm)
  refine le_trans ?_ he.symm.le
  change _ ≤ ∫⁻ y : Network.Volume.Space, above D (Network.Flow.reach x t y / 2)
  rw [layers volume hm,Network.Volume.omega,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((Network.Volume.integrable x t D ht).const_mul 3)
      (.of_forall fun r => mul_nonneg zero_le_three (Network.Volume.density_nonneg _ _ _))]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  refine le_trans ?_ (mul_le_mul_right (measure_mono (plane_cover x t hr.1)) (kernel r))
  rw [← ofReal_measureReal (Network.Volume.mass_finite x t r).ne,kernel,
    ← ENNReal.ofReal_mul (by positivity)]
  unfold Network.Volume.density Network.Volume.mass
  exact le_of_eq (by congr 1; ring)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
