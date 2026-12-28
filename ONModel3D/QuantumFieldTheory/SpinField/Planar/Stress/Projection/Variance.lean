module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Uniform quadratic bound for odd stress readings

The estimate is valid for arbitrary signed coefficients and arbitrary
finite spatial sets. Only oddness in two perpendicular reflection planes
is imposed. In particular there is no assumption on the infrared limit
and no restriction on the separation of the sampling sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2 shift
  mem_shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r : ℕ}

/-- A single odd reflection already forces the mean to vanish. -/
theorem StressParity.integral_zero (h : StressParity X)
    (hc : HasCubicSymmetry ν) (hx : Measurable X) :
    (∫ σ, X σ ∂ν.toMeasure) = 0 := by
  have he : ∃ n : Normal, ∀ σ, X (σ ∘ n.mirror 0) = -X σ := by
    obtain ⟨i, j, hij, h | h⟩ := h
    · refine ⟨Normal.axis i, ?_⟩
      rw [Normal.axis_mirror]
      exact h.1
    · refine ⟨Normal.diag i j hij 1 (.inl rfl), ?_⟩
      rw [Normal.diag_mirror]
      exact h.1
  obtain ⟨n, hn⟩ := he
  obtain ⟨π, s, hs⟩ := mirror_signedPermutation n
  rw [hs] at hn
  have hi := integral_signedPermutation hc π s hx
  simp only [hn, integral_neg] at hi
  exact neg_eq_self.mp hi

theorem StressParity.grid (h : StressParity X)
    (hν : IsReflectionPositiveState ν.toMeasure)
    (hx : IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) X) :
    ∃ v w a, Spatial.UniformGrid ν.toMeasure v w a X ∧ Spatial.Covers (4*r) v w a := by
  obtain ⟨i, j, hij, h⟩ := h
  obtain ⟨k, hik, hjk, hk⟩ := Spatial.third hij
  rw [show 4*r = 2*(2*r) by omega]
  rcases h with h | h
  · refine ⟨_, _, _, Spatial.axis_grid hν hx hij hik hjk ?_ ?_,
      Spatial.covers_axis hij hik hjk hk _⟩
    · funext σ
      rw [Normal.reflect, Normal.axis_mirror]
      exact h.1 σ
    · funext σ
      rw [Normal.reflect, Normal.axis_mirror]
      exact h.2 σ
  · refine ⟨_, _, _, Spatial.diag_grid hν hx hij hik hjk ?_ ?_,
      Spatial.covers_diag hij hik hjk hk _⟩
    · funext σ
      rw [Normal.reflect, Normal.diag_mirror]
      exact h.1 σ
    · funext σ
      rw [Normal.reflect, Normal.diag_mirror]
      exact h.2 σ

theorem StressParity.spatial_variance (h : StressParity X)
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hx : IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) X)
    (Y : Finset Site) (q : Site → ℝ) :
    (∫ σ, (∑ x ∈ Y, q x * X (QFTInfra.Lattice.MaximalCorrelation.translate x σ))^2 ∂ν.toMeasure) ≤
      (9^3*1024 : ℝ) * variance X ν.toMeasure * (r : ℝ)^3 * ∑ x ∈ Y, q x ^ 2 := by
  have hs := (Threshold.reflected hν).1
  obtain ⟨v, w, a, hg, hc⟩ := h.grid hs hx
  let U (x : Site) := q x • shift x X
  have hu (x : Site) : MemLp (U x) 2 ν.toMeasure :=
    (mem_shift hs x hx.memLp).const_smul _
  have hm : MemLp (∑ x ∈ Y, U x) 2 ν.toMeasure :=
    memLp_finsetSum' _ fun x _ => hu x
  have hz : (∫ σ, (∑ x ∈ Y, U x) σ ∂ν.toMeasure) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun x _ => (hu x).integrable (by norm_num))]
    refine Finset.sum_eq_zero fun x _ => ?_
    change (∫ σ, q x * X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) ∂ν.toMeasure) = 0
    rw [integral_const_mul, integral_translate hν _ hx.measurable,
      h.integral_zero hs.cubic hx.measurable, mul_zero]
  have he : (∫ σ, (∑ x ∈ Y, q x * X (QFTInfra.Lattice.MaximalCorrelation.translate x σ))^2 ∂ν.toMeasure) =
      variance (∑ x ∈ Y, U x) ν.toMeasure := by
    rw [variance_eq_sub hm, hz, zero_pow (by decide : 2 ≠ 0), sub_zero]
    simp only [Pi.pow_apply, Finset.sum_apply]
    rfl
  rw [he]
  refine (hg.full hc hs hx.memLp (by omega) Y q).trans ?_
  have hcount : (2 * ((4*r : ℕ) : ℝ) + 1)^3 ≤ (9 * (r : ℝ))^3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast
    linarith only [show (1 : ℝ) ≤ r by exact_mod_cast hr]
  refine (mul_le_mul_of_nonneg_right hcount
    (mul_nonneg (mul_nonneg (by norm_num) (variance_nonneg _ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
  ring

theorem stress_variance (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ (X : Observable) (M : ℝ),
      IsBoundedObservable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ M) →
      StressParity X → ∀ (Y : Finset Site) (q : Site → ℝ),
        (∫ σ, (∑ x ∈ Y, q x * X (QFTInfra.Lattice.MaximalCorrelation.translate x σ))^2 ∂ν.toMeasure) ≤
          C * M^2 * (r : ℝ)^3 * ∑ x ∈ Y, q x ^ 2 := by
  refine ⟨9^3*1024, by norm_num, ?_⟩
  intro r hr X M hx hs hM ho Y q
  have hu : IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) X := by
    refine ⟨hx.1, MemLp.of_bound hx.1.aestronglyMeasurable M (.of_forall fun σ => ?_),
      hs.mono (fun x h => ?_)⟩
    · simpa only [Real.norm_eq_abs] using hM σ
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact mem_box_norm.mp h
  have hv : variance X ν.toMeasure ≤ M^2 := by
    refine (variance_le_expectation_sq hu.memLp.aestronglyMeasurable).trans ?_
    have hi : Integrable (fun σ => X σ ^ 2) ν.toMeasure := hu.memLp.integrable_sq
    have h := integral_mono hi (integrable_const (M^2)) fun σ =>
      (sq_abs (X σ)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hM σ) 2)
    simpa only [Pi.pow_apply, integral_const, probReal_univ, one_smul] using h
  refine (ho.spatial_variance hν hr hu Y q).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
