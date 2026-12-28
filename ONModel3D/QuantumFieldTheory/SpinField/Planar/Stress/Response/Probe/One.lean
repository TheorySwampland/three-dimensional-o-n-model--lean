module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Score

/-! The first-order score is read from a one-position posterior. Its
comparison is separate from the two- and three-point cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open StatisticalMechanics.FixedCenter.Five
open ProbabilityTheory


variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {h a B R : ℝ}

theorem posterior_one (ν : Grid.Law)
    (hS : ∀ j, Measurable (T.signal j))
    (hV : ∀ i d c, Measurable ((normal T h).velocity i d c))
    (y : I × Fin 2 → ℝ) (i : Fin 1 → I) (d : Fin 1 → Axis) :
    posterior ν T.signal y (score T.signal (normal T h).velocity y (i 0) (d 0)) =
      ∫ t, Cluster.value y i 0 t ∂Cluster.joint ν T.signal (normal T h).velocity y i d := by
  rw [Cluster.joint, image, integral_map (Cluster.measurable_tuple hS hV i d).aemeasurable
    (Cluster.measurable_value y i 0).aestronglyMeasurable, posterior_eq_integral ν hS]
  rfl

private theorem score_cost_le (ha : 0 < a) (hB : 1 ≤ B) :
    1 + 2 * scoreCost a B 2 ≤ Cluster.cost a B := by
  have h₂ := scoreCost_pos ha hB 2
  have h₄ := scoreCost_pos ha hB 4
  have h₆ := scoreCost_pos ha hB 6
  unfold Cluster.cost
  dsimp only
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact le_add_of_nonneg_of_le (by positivity) (by nlinarith)

theorem score_gap (ha : 0 < a) (hB : 1 ≤ B) (ht : Bounds ν h a B T)
    (hu : Bounds ν h a B U) {y : I × Fin 2 → ℝ} {z : J × Fin 2 → ℝ}
    (hy : size y ≤ R) (hz : size z ≤ R) {i : Fin 1 → I} {j : Fin 1 → J}
    (d : Fin 1 → Axis) (he : ∀ k c, y (i k, c) = z (j k, c)) :
    |posterior ν T.signal y (score T.signal (normal T h).velocity y (i 0) (d 0)) -
      posterior ν U.signal z (score U.signal (normal U h).velocity z (j 0) (d 0))| ≤
    Cluster.cost a B * R ^ 3 *
      Real.sqrt (tvDist (Cluster.joint ν T.signal (normal T h).velocity y i d)
        (Cluster.joint ν U.signal (normal U h).velocity z j d)) := by
  have hs := fun t => (ht.signal t).measurable
  have hv := fun k b c => (ht.velocity k b c).measurable
  have hs' := fun t => (hu.signal t).measurable
  have hv' := fun k b c => (hu.velocity k b c).measurable
  have hp := Cluster.joint_probability ν hs hv y i d
  have hq := Cluster.joint_probability ν hs' hv' z j d
  have hf : Cluster.value y i = Cluster.value z j := by
    funext k t
    simp only [Cluster.value, he]
  have hr := (one_le_size y).trans hy
  have hleft := Cluster.joint_envelope ha hB ht.signal ht.velocity hy i d
  rw [hf] at hleft
  have hright := Cluster.joint_envelope ha hB hu.signal hu.velocity hz j d
  have hit := (hleft.one 0).pair (hright.one 0) (scoreCost_pos ha hB 2).le
    (zero_lt_one.trans_le hr)
  rw [posterior_one (T := T) (h := h) ν hs hv y i d,
    posterior_one (T := U) (h := h) ν hs' hv' z j d, hf]
  exact hit.gap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (score_cost_le ha hB) (le_self_pow₀ hr (by norm_num : (3:ℕ) ≠ 0))
      (zero_le_one.trans hr) (Cluster.cost_pos ha hB).le) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
