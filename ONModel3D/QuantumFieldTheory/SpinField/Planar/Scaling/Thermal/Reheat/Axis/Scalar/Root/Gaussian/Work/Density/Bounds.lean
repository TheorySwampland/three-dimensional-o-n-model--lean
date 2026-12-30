module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Density.Tensor

/-! Bound the continuum stress table and the gradient on the compact integration domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position strain)
open Stress.Fixed (Observable)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity linearArray)
open Selection.Network.Eliminate.Origin.Cap.Traction (current)
open Design (fraction fraction_pos fraction_le)

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design} {m : ℕ}

/-- Uniform norm bounds on all nine entries of a continuous table. -/
theorem table_bound {E : Type*} [TopologicalSpace E] {K : Set E}
    (hk : IsCompact K) {F : E → Fin 3 → Fin 3 → ℝ}
    (hc : ∀ p t, ContinuousOn (fun y => F y p t) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ p t, |F y p t| ≤ C := by
  choose C hC using fun p t => hk.exists_bound_of_continuousOn (hc p t)
  refine ⟨∑ i, ∑ j, |C i j|,Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _,fun x hx i j =>
      ((hC i j x hx).trans (le_abs_self _)).trans ?_⟩
  exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem gradient_bound (P : Potential) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ D → ∀ p t, |gradient P x p t| ≤ C := by
  have hc (p t : Fin 3) : Continuous fun x => gradient P x p t :=
    (((velocity P t).smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C,hC,h⟩ := table_bound (F := gradient P) (isCompact_closedBall (0:Point 2) D)
    (fun p t => (hc p t).continuousOn)
  exact ⟨C,hC,fun x hx => h _ (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))⟩

theorem origin_bound {F : Entries} (hf : Motion.Regular F) (l : Fin m → Fin 2)
    {U : Set (Config 2 m)} (hu : IsCompact U) {ρ : ℝ} (hρ : 0 < ρ)
    (hap : ∀ y ∈ U, Read.Apart ρ y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ p t, |F m l y p t 0| ≤ C := by
  refine table_bound (F := fun y p t => F m l y p t 0) hu ?_
  intro p t y hy
  have hy' := hap y hy
  have hi : Function.Injective (Fin.cons (0:Point 2) y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,?_⟩
    · rintro ⟨i,hi⟩
      have := hy'.1 i
      rw [hi,norm_zero] at this
      linarith
    intro i k he
    by_contra hne
    have := hy'.2 i k hne
    rw [he,sub_self,norm_zero] at this
    linarith
  exact ((hf l y 0 hi p t).comp (x := y) (f := fun y => (y,(0:Point 2)))
    (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt

theorem contract_bound {A B : Fin 3 → Fin 3 → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) :
    |∑ i, ∑ j, A i j * B i j| ≤ 9*a*b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ∑ _ : Fin 3, a*b) fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_mul (hA i j) (hB i j) (abs_nonneg _) ha
  simp only [Fin.sum_univ_three]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
