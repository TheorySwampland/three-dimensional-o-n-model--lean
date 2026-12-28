module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Original

/-! At every fixed lattice spacing the true state and the
conditional product obtained by redrawing the interior are mutually
absolutely continuous. The comparison is on the full spin space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

def average (F : Observable) : Observable :=
  ⟨fun σ => ∫ x, likelihood S (σ,x) * F (overwrite S (σ,x)) ∂prior (Core S),
    continuous_integral (f := fun σ x => likelihood S (σ,x) * F (overwrite S (σ,x)))
      ((likelihood S).continuous.mul (F.continuous.comp (overwrite S).continuous))⟩

theorem redraw_test (F : Observable) :
    (∫ σ, F σ ∂redrawn S) = ∫ σ, average S F σ ∂vacuum := by
  have hp (p : Pair S) : 0 ≤ likelihood S p := sq_nonneg _
  have hi : Integrable (fun p => likelihood S p * F (overwrite S p))
      (vacuum.prod (prior (Core S))) :=
    ((likelihood S).continuous.mul (F.continuous.comp (overwrite S).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [redrawn,integral_map (overwrite S).continuous.measurable.aemeasurable
    F.continuous.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
    (likelihood S).continuous.measurable.ennreal_ofReal (.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  exact integral_prod _ hi

theorem average_paste (F : Observable) (p : Base S) (x : Config (Core S)) :
    average S F (paste S (p,x)) =
      ∫ y, root S p.2 y ^ 2 * F (paste S (p,y)) ∂prior (Core S) := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  change root S (view S (paste S (p,x))).1 y ^ 2 * F (replace S (paste S (p,x)) y) = _
  rw [view_paste,replace_paste]

theorem redraw_law : redrawn S = (tilted S (product S)).map (paste S) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  let F := G.toContinuousMap
  refine (redraw_test S F).trans ((true_test S (average S F)).trans
    (Eq.trans ?_ (tilt_test S (product_pos S) F).symm))
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [average_paste,integral_mul_const]
  change marginal S p * _ = _
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (mul_assoc ..).symm

theorem equivalent : vacuum ≪ redrawn S ∧ redrawn S ≪ vacuum := by
  rw [actual S,redraw_law]
  exact ⟨(tilted_ac S _ _ (product_pos S)).map (paste S).continuous.measurable,
    (tilted_ac S _ _ (full_pos S)).map (paste S).continuous.measurable⟩

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
