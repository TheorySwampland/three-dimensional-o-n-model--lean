module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Square

import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-!
# Uniform square control for the original lattice pair

Only the single measured magnetic unit is used. The range of exponents
is nonempty by the strict upper bound on the magnetic dimension.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

variable {n : ℕ} {L : Set (Config 2 (n+1))}

/-- Integrated square control on any compact set of centers and spectator
positions. Arbitrarily many integer widths are permitted at each small
physical radius. -/
theorem magneticPair_sq_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3/2)
    (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ R : ℕ+,
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2),
        let F := fun Y => t.val ^ p * magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)
        IntegrableOn (fun Y => F Y ^ 2) L ∧ (∫ Y in L, F Y ^ 2) ≤ C := by
  obtain ⟨D, hD, hd⟩ := twoVertex_sq_bound (by linarith [h.lower] : 0 < p) hp' hL
  obtain ⟨C, hC, hc⟩ := magneticPair_uniform hν hS h hp n
  refine ⟨C^2 * D, by positivity, ?_⟩
  filter_upwards [hc] with t ht R l j s i
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  let F := fun Y => t.val ^ p * magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)
  have hm : Measurable F :=
    measurable_const.mul ((measurable_of_countable (magneticPair ν z t R l j s i)).comp
      (measurable_indices (ratioMesh t R)))
  have he : ∀ᵐ Y ∂volume.restrict L, F Y ^ 2 ≤ C ^ 2 * TwoPointRow.product p v Y ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ht R l j s i)] with Y hY
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hY _
  have hg : IntegrableOn (fun Y => C ^ 2 * TwoPointRow.product p v Y ^ 2) L :=
    (hd v).1.const_mul _
  have hf : IntegrableOn (fun Y => F Y ^ 2) L := by
    refine hg.mono' (hm.pow_const (2 : ℕ)).aestronglyMeasurable ?_
    filter_upwards [he] with Y hY
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hf, (integral_mono_ae hf hg he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hd v).2 (sq_nonneg _)

/-- An arbitrary observation on a subregion can be estimated by its second
moment. The observation and the subregion may depend on the mesh. -/
theorem magneticPair_test_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3/2)
    (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ R : ℕ+,
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2),
      ∀ E ⊆ L, ∀ w : Config 2 (n+1) → ℝ, IntegrableOn (fun Y => w Y ^ 2) E →
        t.val ^ p * |∫ Y in E, w Y * magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)| ≤
          C * Real.sqrt (∫ Y in E, w Y ^ 2) := by
  obtain ⟨C, hC, hc⟩ := magneticPair_sq_bound hν hS h hp hp' hL
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc] with t ht R l j s i E hE w hw
  obtain ⟨hi, hu⟩ := ht R l j s i
  have hd := (integral_mono_measure (Measure.restrict_mono hE le_rfl)
    (ae_of_all _ fun _ => sq_nonneg _) hi).trans hu
  have hb := OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := w)
    (g := fun Y => t.val ^ p * magneticPair ν z t R l j s i (indices (ratioMesh t R) Y))
    hw (hi.mono_set hE)
  simp only [mul_left_comm (w _) (t.val ^ p), integral_const_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg t.property.le p)] at hb
  rw [mul_comm (Real.sqrt C)]
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
