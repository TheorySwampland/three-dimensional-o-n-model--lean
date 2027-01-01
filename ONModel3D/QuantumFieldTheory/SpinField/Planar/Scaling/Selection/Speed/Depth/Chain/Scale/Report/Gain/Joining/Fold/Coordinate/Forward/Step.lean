module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Edge

/-! The first component of a single exact orbit equation transports the entire detector variation to the next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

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

private theorem first_part (h : T 0 = 0) (L : FormalMultilinearSeries ℝ X (F →L[ℝ] F)) (u : F) :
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


theorem transport (h₀ : T 0 = 0) (hz : ∀ i, P i 0 = 0) (i : ℤ)
    (h : ∀ k w, right L (P (i+1) k w) - left T L u (P i k w) =
        (update T L u).comp (Orbit.pair P i) k w) :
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
  rw [← he,first_part h₀ L u,Kernel.sum_comp,ha,ha,hc]
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  have ht := congrArg Prod.fst (h k v)
  change (P (i+1) k v).1 - first T (P i k v).1 =
    ((update T L u).comp (Orbit.pair P i) k v).1 at ht
  change first T (P i k v).1 + ((update T L u).comp (Orbit.pair P i) k v).1 = _
  rw [← ht,add_sub_cancel]
  rfl


end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
