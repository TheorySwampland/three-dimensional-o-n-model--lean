module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Integral

/-!
# The center integral for the direct contraction

All spectator singularities are independent of the center. Integrating
over the center first gives the full three-dimensional ball volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Slice.Leg
open Metric

variable {n : ℕ} {p r R : ℝ} {L : Set (Config 2 (n+1))}

theorem tailWeight_nonneg (p : ℝ) (y : Config 2 n) : 0 ≤ tailWeight p y :=
  Finset.prod_nonneg fun i _ => zero_le_one.trans (spectator_one_le p y i)

theorem tailWeight_integrable (hp : 0 < p) (hp' : p < 3) (hL : IsCompact L) :
    IntegrableOn (fun Y => tailWeight p (Fin.tail Y)) L := by
  have hm : Measurable (fun Y : Config 2 (n+1) => tailWeight p (Fin.tail Y)) := by
    unfold tailWeight spectator
    simp only [Fin.tail_def]
    fun_prop
  refine ((twoVertex_integrable hp hp' 0 n).integrableOn_isCompact hL).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  rw [Real.norm_of_nonneg (tailWeight_nonneg _ _)]
  exact Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (spectator_one_le p _ i))
    (fun i _ => spectator_le p 0 _ _ i)

/-- The compact spectator window is independent of the contact radius. -/
def centered (R r : ℝ) (k : Fin n) : Set (Config 2 (n+1)) :=
  {Y | ‖Fin.tail Y‖ ≤ R ∧ ‖Y 0 - Fin.tail Y k‖ ≤ r}

theorem compact_centered (hR : 0 ≤ R) (hr : 0 ≤ r) (k : Fin n) :
    IsCompact (centered R r k) := by
  refine (isCompact_closedBall 0 (r+R)).of_isClosed_subset ?_ ?_
  · have ht : Continuous (fun Y : Config 2 (n+1) => Fin.tail Y) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (isClosed_le ht.norm continuous_const).inter
      (isClosed_le ((continuous_apply 0).sub (continuous_apply k.succ)).norm continuous_const)
  · intro Y hY
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (add_nonneg hr hR)).mpr fun i => ?_
    have h (j : Fin n) : ‖Y j.succ‖ ≤ R :=
      (norm_le_pi_norm (Fin.tail Y) j).trans hY.1
    cases i using Fin.cases with
    | zero => exact (norm_le_norm_sub_add (Y 0) (Fin.tail Y k)).trans (add_le_add hY.2 (h k))
    | succ i => exact (h i).trans (le_add_of_nonneg_left hr)

/-- No loss of a magnetic power on the centered ball. -/
theorem integral_centered (hp : 0 < p) (hp' : p < 3) (hR : 0 ≤ R) (hr : 0 ≤ r) (k : Fin n) :
    (∫ Y in centered R r k, tailWeight p (Fin.tail Y)) =
      r ^ 3 * volume.real (closedBall (0 : Point 2) 1) *
        (∫ y in closedBall (0 : Config 2 n) R, tailWeight p y) := by
  classical
  let F := (centered R r k).indicator (fun Y => tailWeight p (Fin.tail Y))
  have hE := compact_centered hR hr k
  have hi : Integrable F :=
    (integrable_indicator_iff hE.measurableSet).mpr (tailWeight_integrable hp hp' hE)
  have hm := (volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0).symm
  have hc : Integrable (fun q : Point 2 × Config 2 n => F (Fin.cons q.1 q.2)) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero'] using
        (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  rw [← integral_indicator hE.measurableSet, ← integral_cons F]
  refine (integral_prod_symm _ hc).trans ?_
  rw [← integral_indicator isClosed_closedBall.measurableSet, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : ‖y‖ ≤ R
  · have he : (fun x : Point 2 => F (Fin.cons x y)) =
        (closedBall (y k) r).indicator (fun _ => tailWeight p y) := by
      ext x
      simp [F, Set.indicator, centered, hy, mem_closedBall, dist_eq_norm]
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    rw [he, integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      Measure.addHaar_real_closedBall' volume _ hr, hdim, Set.indicator_of_mem]
    rwa [mem_closedBall, dist_zero_right]
  · simp [F, Set.indicator, centered, hy, mem_closedBall]

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
