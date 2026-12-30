module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cut

/-! A rank-one slit tested on both sides of its central layer.
The extra future reading is exterior to the aperture and so survives
the resampling used to identify the disk matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

theorem reverse_twice (X : Observable) : reverse (reverse X) = X := by
  apply ContinuousMap.ext
  intro σ
  change X (reindex (mirror 2 0) (reindex (mirror 2 0) σ)) = X σ
  exact congrArg X (by simpa only [Stiffness.Markov.mirror_symm] using
    Stiffness.Markov.reindex_symm (mirror 2 0) σ)

theorem project_reverse (X : Observable) : project0 (reverse X) = project0 X := by
  apply Cross.Plane.embed.injective
  apply Lp.ext
  have hm : Stiffness.Markov.given Transfer.law (plane 0) (reverse X) =ᵐ[vacuum]
      value (project0 X) :=
    (Stiffness.Markov.given_mirror NonGaussian.Threshold.betaChi_pos Transfer.phase
      (Wall.integrable X)).trans (projected X).symm
  exact (Cross.Plane.agrees _).trans (((projected _).trans hm).trans
    (Cross.Plane.agrees _).symm)

theorem before_first (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    DependsOn (reverse Y) (Stiffness.Markov.lower 2 (-1)) := by
  intro σ τ he
  apply hy
  intro x hx
  refine he (mirror 2 0 x) ?_
  change 1 ≤ x 2 at hx
  change mirror 2 0 x 2 ≤ -1
  rw [Stiffness.Markov.mirror_apply]
  omega

theorem before_zero (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) : DependsOn (reverse Y) (Stiffness.Markov.lower 2 0) :=
  fun _ _ he => before_first hy fun x hx => he x
    ((show x 2 ≤ -1 from hx).trans (by decide : (-1:ℤ) ≤ 0))

private theorem away (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    DependsOn (reverse Y) (square h : Set Site)ᶜ := by
  intro σ τ he
  refine before_first hy fun x hx => he x ?_
  intro hh
  have hm := (Finset.mem_filter.mp hh).2
  exact (show x 2 ≤ -1 from hx).not_gt (by rw [hm]; decide)

theorem matrix (hh : 1 ≤ h) (U : Exterior h) (g p q : Test (Patch h))
    (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    ⟪project0 (vector U g),project0 (element p q * Y)⟫_ℝ =
      ⟪lift g,lift q⟫_ℝ * ⟪project0 Y,project0 (vector U p)⟫_ℝ := by
  have hd : DependsOn (reverse (element p q * Y)) (Stiffness.Markov.lower 2 0) :=
    fun _ _ e => congrArg₂ (· * ·) (before p q e) (before_zero hy e)
  have hp (A : Observable) := Wall.pull (A := square h) A
    (reverse Y).continuous.measurable (away hy) (Wall.integrable _)
  have ht := resample hh U (unit h) 1 g p q
  have hu : (unit h).val = 1 := rfl
  rw [hu,one_mul,mul_one] at ht
  rw [folded (vector_before U g) hd,real_inner_comm (project0 (vector U p)) (project0 Y),
    folded (vector_before U p) (before_zero hy)]
  refine Eq.trans ?_ (congrArg (⟪lift g,lift q⟫_ℝ * ·) (hp (vector U p)).symm)
  refine Eq.trans ?_ ((hp (vector U g * reverse (element p q))).trans ?_)
  · exact integral_congr_ae (.of_forall fun σ => (mul_assoc _ _ _).symm)
  simp only [vector,ht]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem rank_one (hh : 1 ≤ h) (p q : Test (Patch h)) (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    project0 (element p q * Y) =
      adjoint ((extension hh).act (rankOne ℝ (lift p) (lift q))) (project0 Y) := by
  refine (extension hh).adjoint_rank_one (intertwines hh) (total hh) dense fun U g => ?_
  rw [attach_lift hh,attach_lift hh]
  exact matrix hh U g p q hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
