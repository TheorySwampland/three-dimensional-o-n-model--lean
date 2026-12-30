module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Position

/-! Restore the linear part of the forward orbit equation and
evaluate the resulting step at the pinned coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open Layer.Word (profile)
open scoped Topology

section
universe u
variable {X : Type} {F : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : FormalMultilinearSeries ℝ X X} {L : FormalMultilinearSeries ℝ X (F →L[ℝ] F)}
    {u : F} {P : ℤ → FormalMultilinearSeries ℝ X (X × F)}

private theorem split (h : T 0 = 0) (L : FormalMultilinearSeries ℝ X (F →L[ℝ] F)) (u : F) :
    T.compContinuousLinearMap (potential X F) =
      ((first T).comp (potential X F)).compFormalMultilinearSeries
        (FormalMultilinearSeries.id ℝ (Layers X F) 0) +
      (ContinuousLinearMap.fst ℝ X F).compFormalMultilinearSeries (update T L u) := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  match k with
  | 0 =>
    simp only [FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',id_apply_zero,map_zero,
      update,_root_.zero_apply,add_zero]
    change T 0 (potential X F ∘ v) = 0
    rw [h]
    rfl
  | 1 =>
    have hv : v = fun _ => v 0 := funext fun j => congrArg v (Subsingleton.elim _ _)
    rw [hv]
    simp only [FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',id_apply_one,update,
      _root_.zero_apply,map_zero,add_zero]
    rfl
  | k+2 =>
    simp only [FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',
      id_apply_of_one_lt ℝ (Layers X F) 0 (show 1 < k+2 by omega),_root_.zero_apply,map_zero,
      zero_add]
    rfl

theorem advance (h : Orbit.Solves (left T L u) (right L) (update T L u) P)
    (h₀ : T 0 = 0) (hz : ∀ i, P i 0 = 0) (i : ℤ) :
    T.comp (Kernel.variation P i) = Kernel.variation P (i+1) := by
  have hc : (FormalMultilinearSeries.id ℝ (Layers X F) 0).comp (Orbit.pair P i) =
      Orbit.pair P i := id_comp' _ _ 0 (by rw [Kernel.pair_zero hz]; rfl)
  have he : (T.compContinuousLinearMap (potential X F)).comp (Orbit.pair P i) =
      T.comp (Kernel.variation P i) := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
    exact sum_congr rfl fun _ _ => rfl
  have ha {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : Y →L[ℝ] X)
      (Q : FormalMultilinearSeries ℝ (Layers X F) Y) :
      (J.compFormalMultilinearSeries Q).comp (Orbit.pair P i) =
        J.compFormalMultilinearSeries (Q.comp (Orbit.pair P i)) := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',FormalMultilinearSeries.comp,
      _root_.sum_apply,map_sum,compAlongComposition_apply]
  rw [← he,split h₀ L u,Kernel.sum_comp,ha,ha,hc]
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  have ht := congrArg Prod.fst (h.equation i k v)
  change (P (i+1) k v).1 - first T (P i k v).1 =
    ((update T L u).comp (Orbit.pair P i) k v).1 at ht
  change first T (P i k v).1 + ((update T L u).comp (Orbit.pair P i) k v).1 = _
  rw [← ht,add_sub_cancel]
  rfl

end

section
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D D' : Detector A X} {u : E →L[ℝ] ℝ}
    {P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ))}
variable (h : Kernel.Normalized (r.forward D') (r.posterior u) u B.mass (B.cylinders.operator D) P)

include h in
theorem next (hu : u B.one = 1) (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) :
    (reading X (B.cylinders.operator D)).compFormalMultilinearSeries (P 1) = r.forward D' := by
  rw [position h hu hd,← show (0:ℤ)+1 = 1 from zero_add _,
    ← advance h.solves (r.forward_zero D') h.centered,start h hu hd,FormalMultilinearSeries.comp_id]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
