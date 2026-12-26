module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Definition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher

/-! The two potential gradients determine both endpoints on a set of full measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Potential
open scoped Topology

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {c : ℝ → ℝ}
  {φ ψ p q : (ι → ℝ) → ℝ} {x y a d : ι → ℝ} {μ ν : Measure (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)

theorem Smooth.hasFDerivAt_left (hc : Smooth c) (x y : E) :
    HasFDerivAt (fun u => cost c (u, y)) (dotProductCLM (speed c (x, y))) x := by
  let P : ι → E →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have h (i : ι) : HasFDerivAt (fun u : E => c (u i - y i))
      (deriv c (x i - y i) • P i) x :=
    (hc.hasDerivAt _).comp_hasFDerivAt x ((P i).hasFDerivAt.sub_const (y i))
  have e : dotProductCLM (speed c (x, y)) = ∑ i, deriv c (x i - y i) • P i := by
    ext v
    simp [speed, dotProduct, P]
  rw [e]
  exact HasFDerivAt.fun_sum fun i _ => h i

theorem Smooth.hasFDerivAt_right (hc : Smooth c) (x y : E) :
    HasFDerivAt (fun u => cost c (x, u)) (-dotProductCLM (speed c (x, y))) y := by
  let P : ι → E →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have h (i : ι) : HasFDerivAt (fun u : E => c (x i - u i))
      (deriv c (x i - y i) • -P i) y :=
    (hc.hasDerivAt _).comp_hasFDerivAt y ((P i).hasFDerivAt.const_sub (x i))
  have e : -dotProductCLM (speed c (x, y)) = ∑ i, deriv c (x i - y i) • -P i := by
    ext v
    simp [speed, dotProduct, P, Finset.sum_neg_distrib]
  rw [e]
  exact HasFDerivAt.fun_sum fun i _ => h i

theorem Dual.fderiv_left (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    (hx : x ∈ interior K) (hy : y ∈ K) (he : φ x + ψ y = cost c (x, y))
    (hφ : DifferentiableAt ℝ φ x) : fderiv ℝ φ x = dotProductCLM (speed c (x, y)) := by
  have hm : IsLocalMin (fun u => cost c (u, y) - φ u) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with u hu
    change cost c (x, y) - φ x ≤ cost c (u, y) - φ u
    linarith only [he, h.le u hu y hy]
  exact (sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    ((hc.hasFDerivAt_left x y).sub hφ.hasFDerivAt))).symm

theorem Dual.fderiv_right (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    (hx : x ∈ K) (hy : y ∈ interior K) (he : φ x + ψ y = cost c (x, y))
    (hψ : DifferentiableAt ℝ ψ y) : fderiv ℝ ψ y = -dotProductCLM (speed c (x, y)) := by
  have hm : IsLocalMin (fun u => cost c (x, u) - ψ u) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with u hu
    change cost c (x, y) - ψ y ≤ cost c (x, u) - ψ u
    linarith only [he, h.le x hx u hu]
  exact (sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    ((hc.hasFDerivAt_right x y).sub hψ.hasFDerivAt))).symm

/-- Retain only interior contact pairs with both gradients defined. -/
def graph (K : Set E) (c : ℝ → ℝ) (φ ψ : E → ℝ) : Set (E × E) :=
  {z | z.1 ∈ interior K ∧ z.2 ∈ interior K ∧ φ z.1 + ψ z.2 = cost c z ∧
    DifferentiableAt ℝ φ z.1 ∧ DifferentiableAt ℝ ψ z.2}

theorem Dual.measurableSet_graph (h : Dual K (cost c) π φ ψ) (hc : Smooth c) :
    MeasurableSet (graph K c φ ψ) := by
  have e : MeasurableSet {z : E × E | φ z.1 + ψ z.2 = cost c z} :=
    (isClosed_eq ((h.left.choose_spec.continuous.comp continuous_fst).add
      (h.right.choose_spec.continuous.comp continuous_snd)) (continuous_cost hc.contDiff.continuous)
      ).measurableSet
  have hK : MeasurableSet (interior K) := isOpen_interior.measurableSet
  exact (hK.preimage measurable_fst).inter ((hK.preimage measurable_snd).inter
    (e.inter (((measurableSet_of_differentiableAt ℝ φ).preimage measurable_fst).inter
      ((measurableSet_of_differentiableAt ℝ ψ).preimage measurable_snd))))

theorem HasDensity.ae_interior (h : HasDensity (Icc a d) p μ) :
    ∀ᵐ x ∂μ, x ∈ interior (Icc a d) := by
  have he : interior (Icc a d) =ᵐ[volume] Icc a d := by
    rw [← pi_univ_Icc, interior_pi_set (finite_univ), pi_univ_Icc]
    simp_rw [interior_Icc]
    exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)
  filter_upwards [h.absolutelyContinuous.ae_le he, h.ae_mem measurableSet_Icc] with x hx hx'
  exact hx.mpr hx'

theorem Dual.ae_graph (h : Dual (Icc a d) (cost c) π φ ψ) (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    ∀ᵐ z ∂π, z ∈ graph (Icc a d) c φ ψ := by
  have hl := hπ.ae_fst (hp.absolutelyContinuous.ae_le h.left.choose_spec.ae_differentiableAt)
  have hr := hπ.ae_snd (hq.absolutelyContinuous.ae_le h.right.choose_spec.ae_differentiableAt)
  filter_upwards [hπ.ae_fst hp.ae_interior, hπ.ae_snd hq.ae_interior, h.eq, hl, hr]
    with z hx hy he hφ hψ
  exact ⟨hx, hy, he, hφ, hψ⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
