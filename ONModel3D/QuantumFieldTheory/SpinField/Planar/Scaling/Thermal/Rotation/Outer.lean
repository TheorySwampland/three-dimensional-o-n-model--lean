module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Away from the displacement origin the envelope from the lattice
is integrable on the support of the common-position average. Cutting
at Euclidean radius keeps this part of the limit rotation invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat OrderedPhase OrderedPhase.Rotation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply)
open scoped Topology

def outside (δ : ℝ) : Set (Point 2) := {z | δ ≤ Interaction.radius z}

theorem measurableSet_outside (δ : ℝ) : MeasurableSet (outside δ) :=
  (isClosed_le continuous_const Collision.radius_continuous).measurableSet

theorem outer_limit {b : ℕ → Band} {u : ℕ → ℕ} {C : Point 2 → ℝ}
    (hu : Tendsto u atTop atTop)
    (hl : ∀ z : Point 2, z ≠ 0 → Tendsto (fun i => pairDensity (b i) (u i) z) atTop (𝓝 (C z)))
    (f : RealTest) (hf : HasCompactSupport (⇑f)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => ∫ z in outside δ,
      pairDensity (b i) (u i) z * gridAverage (scale (u i)) f f z) atTop
        (𝓝 (∫ z in outside δ, C z * averaged f f z)) := by
  obtain ⟨L,M,_,_,hb⟩ := exists_gridAverage_bound f f hf hf
  let B := gridDecayConstant * ((δ / 4)⁻¹ ^ 3 + (δ / 4)⁻¹) / 2
  let U := Metric.closedBall (0 : Point 2) L
  have hi : Integrable (U.indicator (fun _ => B * M)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have ht : 0 < δ / 4 := by positivity
  have ha : Tendsto (fun i => (mesh (u i)).val) atTop (𝓝 0) := mesh_vanishing hu
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun i => ?_) ?_ (hi.mono_measure Measure.restrict_le_self) ?_
  · exact ((measurable_pairDensity (b i) (u i)).mul
      (measurable_gridAverage (scale (u i)) f f)).aestronglyMeasurable
  · filter_upwards [eventually_fine (grows hu), ha.eventually_le_const ht] with i hR hmesh
    filter_upwards [ae_restrict_mem (measurableSet_outside δ)] with z hz
    obtain ⟨h₁,h₂⟩ := hb (scale (u i)) hR z
    by_cases hm : z ∈ U
    · rw [Set.indicator_of_mem hm, norm_mul, Real.norm_of_nonneg (pairDensity_nonneg _ _ _)]
      have hd : δ ≤ 2 * ‖z‖ := le_trans hz (Collision.Ring.radius_le_two_norm z)
      have hk : pairDensity (b i) (u i) z ≤ B := pairDensity_far _ _ ht hmesh (by linarith only [hd])
      exact mul_le_mul hk h₁ (norm_nonneg _) ((pairDensity_nonneg _ _ _).trans hk)
    · have hz' : L < ‖z‖ := by simpa [U, Metric.mem_closedBall] using hm
      rw [Set.indicator_of_notMem hm, h₂ hz', mul_zero, norm_zero]
  · filter_upwards [ae_restrict_mem (measurableSet_outside δ)] with z hz
    have hd : δ ≤ 2 * ‖z‖ := le_trans hz (Collision.Ring.radius_le_two_norm z)
    have hn : z ≠ 0 := by
      rintro rfl
      simp only [norm_zero, mul_zero] at hd
      exact hδ.not_ge hd
    exact (hl z hn).mul (tendsto_gridAverage (grows hu) f f hf hf z)

variable (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)

include hd in
theorem averaged_rotation (f : RealTest) (z : Point 2) :
    averaged (rotationRealTestCLM Q hQ f) (rotationRealTestCLM Q hQ f) z =
      averaged f f (Q.mulVec z) := by
  have he := (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding
  refine Eq.trans ?_ ((Spectral.preserving_rotation Q hQ hd).integral_comp he
    (fun x => f x * f (x + Q.mulVec z)))
  simp only [averaged, rotationRealTestCLM_apply, Matrix.mulVec_add]

include hd in
theorem outer_rotation {C : Point 2 → ℝ} (hc : ∀ z, C (Q.mulVec z) = C z)
    (f : RealTest) (δ : ℝ) :
    (∫ z in outside δ, C z *
      averaged (rotationRealTestCLM Q hQ f) (rotationRealTestCLM Q hQ f) z) =
      ∫ z in outside δ, C z * averaged f f z := by
  have he := (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding
  rw [← integral_indicator (measurableSet_outside δ), ← integral_indicator (measurableSet_outside δ)]
  refine Eq.trans ?_ ((Spectral.preserving_rotation Q hQ hd).integral_comp he
    ((outside δ).indicator (fun z => C z * averaged f f z)))
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [Set.indicator, outside, Set.mem_ofPred_eq, Stress.Geometry.interaction_radius,
      Stress.Geometry.radius_mulVec hQ, hc, averaged_rotation Q hQ hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
