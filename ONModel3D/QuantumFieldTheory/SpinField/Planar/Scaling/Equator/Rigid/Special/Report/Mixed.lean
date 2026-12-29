module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Transport

/-! Every probe index has its own linear change of basis. The
same change applies after integrating the independent report noise. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Stress Stress.Fixed.Construction.Posterior
open Stress.Fixed.Construction.Mesh.Grid (twelfth dimension noise noise_integral)
open Stress.Shear.Net.Law (Table)
open scoped Classical

variable {I : Type} [Fintype I] {μ : FieldLaw 2}
    {T U : Table I} {c B : ℝ} {n : ℕ}
    {θ : Field 2 ≃ᵐ Field 2} {Q : Tensor}
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (hs : ∀ i j ω, T.S (i,j) (θ ω) = U.S (i,j) ω)
    (hv : ∀ i b j ω, T.V i b j (θ ω) = ∑ d, frame Q b d * U.V i d j ω)
    (ht : T.Valid μ c B) (hu : U.Valid μ c B)

include hs hθ hv ht hu in
theorem mixed_frame (y : I × Fin 2 → ℝ)
    (hn : 2 ≤ n) (hn' : n ≤ 3) (i : Fin n → I) (b : Fin n → Axis) :
    mixed μ T.S T.V y n i b =
      ∑ d : Fin n → Axis, (∏ k, frame Q (b k) (d k)) * mixed μ U.S U.V y n i d := by
  rw [← (mixed_center y ht hn hn' i b).2]
  simp_rw [← fun d => (mixed_center y hu hn hn' i d).2]
  refine posterior_frame (J := Fin n → Axis) hθ hs y (fun d => ∏ k, frame Q (b k) (d k))
    (∏ j, centered μ T y (i j) (b j)) (fun d => ∏ j, centered μ U y (i j) (d j))
    (fun d => (mixed_center y hu hn hn' i d).1) ?_
  intro ω
  simp only [Finset.prod_apply,center_frame hθ hs hv y hu]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Axis)]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

private theorem integrable_mixed (h : U.Valid μ c B)
    (x : I × Fin 2 → ℝ) (i : Fin n → I) (b : Fin n → Axis) :
    Integrable (fun ξ => mixed μ U.S U.V (x + ξ) n i b) (noise I) := by
  let F (ξ : I × Fin 2 → ℝ) := mixed μ U.S U.V (x + ξ) n i b
  have hm : Measurable F := (measurable_mixed μ (fun k => (h.signal k).measurable)
    (fun j d l => (h.velocity j d l).measurable) n i b).comp (measurable_const.add measurable_id)
  let A (ξ : I × Fin 2 → ℝ) := mixedCost c B ^ 2 * (5 * dimension I) ^ 6 *
    (1 + twelfth x + twelfth ξ)
  have hi : Integrable A (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hj : Integrable (fun ξ => F ξ ^ 2) (noise I) := hi.mono_nonneg
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall (mixed_sq_noise h.rate h.bound h.signal h.velocity n i b x))
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj).integrable (by norm_num)

include hs hθ hv ht hu in
theorem read_frame (hn : 2 ≤ n) (hn' : n ≤ 3) (i : Fin n → I) (b : Fin n → Axis)
    (ω : Field 2) :
    T.read μ n i b (θ ω) = ∑ d : Fin n → Axis,
      (∏ k, frame Q (b k) (d k)) * U.read μ n i d ω := by
  have he : (fun k => T.S k (θ ω)) = fun k => U.S k ω :=
    funext fun ⟨a,j⟩ => hs a j ω
  unfold Table.read meanMixed
  rw [he]
  simp_rw [fun y => mixed_frame hθ hs hv ht hu y hn hn' i b]
  rw [integral_finsetSum _ (fun d _ =>
    (integrable_mixed hu (fun k => U.S k ω) i d).const_mul _)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
