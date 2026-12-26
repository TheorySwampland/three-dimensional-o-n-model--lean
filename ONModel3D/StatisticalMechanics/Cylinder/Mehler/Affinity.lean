module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Twist
import Mathlib.Tactic

/-! The overlap of two transition amplitudes is a twisted trace divided by the two Hilbert norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem overlap (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (y z : I → ℝ) : (∫ x, D u x y * D v x z ∂ν I) = D (u * v) z y := by
  rw [symmetric (mul_mem hu hv) z y, ← compose hu hv]
  exact integral_congr_ae (ae_of_all _ fun x => by
    exact congrArg₂ (· * ·) (symmetric hu x y) (symmetric hv x z))

theorem integrable_pos {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {m : ℝ} (he : (∫ x, f x ∂μ) = m) (hm : 0 < m) : Integrable f μ :=
  by_contra fun hn => hm.ne ((integral_undef hn).symm.trans he)

variable [DecidableEq I] {Q : Matrix I I ℝ}

theorem integrable_overlap (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Qᵀ * Q = 1) :
    Integrable (fun p => D u p.1 p.2 * D v p.1 (Q *ᵥ p.2)) ((ν I).prod (ν I)) := by
  have h : Continuous (fun p : (I → ℝ) × (I → ℝ) => (p.1, Q *ᵥ p.2)) :=
    continuous_fst.prodMk (Q.toLin'.continuous_of_finiteDimensional.comp continuous_snd)
  have hf : Continuous (fun p : (I → ℝ) × (I → ℝ) => D u p.1 p.2 * D v p.1 (Q *ᵥ p.2)) := by
    have h' : Continuous (fun p : (I → ℝ) × (I → ℝ) => D v p.1 (Q *ᵥ p.2)) := by
      simpa only [Function.comp_def] using (continuous_D (I := I) v).comp h
    exact (continuous_D (I := I) u).mul h'
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
    integrable_pos (overlap hu hv y (Q *ᵥ y)) (D_pos (mul_mem hu hv) _ _), ?_⟩
  have hw (x y : I → ℝ) :
      ‖D u x y * D v x (Q *ᵥ y)‖ = D u x y * D v x (Q *ᵥ y) :=
    Real.norm_of_nonneg (mul_pos (D_pos hu _ _) (D_pos hv _ _)).le
  simp only [hw, overlap hu hv]
  exact integrable_pos (twist (mul_mem hu hv) hQ) (inv_pos.mpr (det_pos (mul_mem hu hv) hQ))

theorem integral_overlap (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Qᵀ * Q = 1) :
    (∫ p, D u p.1 p.2 * D v p.1 (Q *ᵥ p.2) ∂(ν I).prod (ν I)) =
      (1 - (u * v) • Q).det⁻¹ := by
  rw [integral_prod_symm _ (integrable_overlap hu hv hQ)]
  simp only [overlap hu hv]
  exact twist (mul_mem hu hv) hQ

theorem affinity (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Qᵀ * Q = 1) :
    (∫ p, U u p.1 p.2 * U v p.1 (Q *ᵥ p.2) ∂(ν I).prod (ν I)) =
      (1 - (u * v) • Q).det⁻¹ / (√(trace I (u ^ 2)) * √(trace I (v ^ 2))) := by
  simp only [U, div_mul_div_comm]
  rw [integral_div, integral_overlap hu hv hQ]

theorem affinity_same (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hQ : Qᵀ * Q = 1) :
    (∫ p, U u p.1 p.2 * U u p.1 (Q *ᵥ p.2) ∂(ν I).prod (ν I)) =
      (1 - u ^ 2) ^ Fintype.card I / (1 - u ^ 2 • Q).det := by
  rw [affinity hu hu hQ, ← sq, Real.mul_self_sqrt (trace_pos I (sq_mem hu)).le,
    trace, div_inv_eq_mul, mul_comm, div_eq_mul_inv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
