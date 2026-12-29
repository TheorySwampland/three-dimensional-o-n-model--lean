module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primitive.Ray.Continuity
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! The two-time inner products are scalar readings even when the
vacuum Hilbert space depends on the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

theorem ray_norm_sq_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {E : X → Type*} [∀ Q, NormedAddCommGroup (E Q)] [∀ Q, InnerProductSpace ℂ (E Q)]
    [∀ Q, CompleteSpace (E Q)] {V : ∀ Q, ℝ → E Q} {t C : ℝ} (ht : 0 < t)
    (hc : ∀ Q, ContinuousOn (V Q) (Ioi 0))
    (hb : ∀ Q r, 0 < r → ‖V Q r‖ ≤ C * (r^4)⁻¹)
    (hinner : ∀ r u, t < r → t < u → Continuous (fun Q => ⟪V Q r, V Q u⟫_ℂ)) :
    Continuous (fun Q => ‖ray (V Q) t‖^2) := by
  let μ := volume.restrict (Ioi t)
  let F (Q : X) (z : ℝ × ℝ) := (⟪V Q z.1, V Q z.2⟫_ℂ).re
  let B (r : ℝ) := C * (r^4)⁻¹
  have hV (Q : X) : Integrable (V Q) μ := ray_integrable (hc Q) (hb Q) ht
  have hn (Q : X) : ‖ray (V Q) t‖^2 = 9 * ∫ z, F Q z ∂μ.prod μ :=
    ray_norm_sq_eq_integral (hV Q)
  have hmem : ∀ᵐ r ∂μ, t < r := ae_restrict_mem measurableSet_Ioi
  have hpair : ∀ᵐ z ∂μ.prod μ, z ∈ Ioi t ×ˢ Ioi t := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    exact hmem.mono fun _ hr => hmem.mono fun _ hu => ⟨hr, hu⟩
  have hm (Q : X) : AEStronglyMeasurable (F Q) (μ.prod μ) := by
    have h : Continuous (fun p : E Q × E Q => (⟪p.1, p.2⟫_ℂ).re) :=
      Complex.continuous_re.comp continuous_inner
    exact h.comp_aestronglyMeasurable ((hV Q).1.comp_fst.prodMk (hV Q).1.comp_snd)
  have hdom (Q : X) : ∀ᵐ z ∂μ.prod μ, ‖F Q z‖ ≤ B z.1 * B z.2 := by
    filter_upwards [hpair] with z hz
    have hr := hb Q z.1 (ht.trans hz.1)
    have hu := hb Q z.2 (ht.trans hz.2)
    calc
      ‖F Q z‖ = |(⟪V Q z.1, V Q z.2⟫_ℂ).re| := Real.norm_eq_abs _
      _ ≤ ‖⟪V Q z.1, V Q z.2⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖V Q z.1‖ * ‖V Q z.2‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul hr hu (norm_nonneg _) ((norm_nonneg _).trans hr)
  have hB : Integrable B μ := ray_weight_integrable C ht
  simp_rw [hn]
  refine continuous_iff_continuousAt.mpr fun Q => ?_
  have hlim : ∀ᵐ z ∂μ.prod μ, Tendsto (F · z) (𝓝 Q) (𝓝 (F Q z)) :=
    hpair.mono fun z hz =>
      (Complex.continuous_re.tendsto _).comp ((hinner z.1 z.2 hz.1 hz.2).tendsto Q)
  exact (tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
    (.of_forall hdom) (hB.mul_prod hB) hlim).const_mul (9:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
