module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior
import Mathlib.Tactic.FinCases

/-! Separate two wall tests inside the parent's own free reference
box. No infinite-volume limit is taken before multiplying the two
small prediction bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

variable {H : ℝ} {L R n : ℕ} {F : Observable} {x y : Site}

private theorem finite_product (hH : 0 < H) (hp : Pin H) (hr : 1 ≤ R)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box R : Set Site))
    {z : Fin n → Site} (hz : Apart z R)
    (hl : ∀ i, translated (z i) (box (4*R)) ⊆ box (4*L)) :
    (∫ σ, ∏ i, |F (StatisticalMechanics.shift (z i) σ)| ∂(freeCube L).toMeasure) ≤
      H^n * (∫ σ, |F σ| ∂(freeCube R).toMeasure)^n := by
  have h : WallGate.Family (box (4*L)) (fun i => translated (z i) (box (4*R)))
      (fun i => translated (z i) (box R)) (fun i => translated (z i) (cubeWall (4*R))) :=
    ⟨hl,WallGate.apart_disjoint hz,fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have hu := h.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
    (C := fun _ => H) (F := fun i => F ∘ StatisticalMechanics.shift (z i))
    (fun _ => hH) (fun i => (hp _ hr).move_by (z i))
    (fun i => hf.translate (z i)) (fun i => shift_dependsOn hs (z i))
  simp only [Function.comp_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hu
  refine hu.trans_eq (congrArg (H^n * ·) ?_)
  have he (i : Fin n) := WallGate.shifted_integral hf.1.abs (z i) (box (4*R))
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,freeCube]

theorem finite_one (hH : 0 < H) (hp : Pin H) (hr : 1 ≤ R)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box R : Set Site))
    (hl : translated x (box (4*R)) ⊆ box (4*L)) :
    (∫ σ, |F (StatisticalMechanics.shift x σ)| ∂(freeCube L).toMeasure) ≤
      H * ∫ σ, |F σ| ∂(freeCube R).toMeasure := by
  have hz : Apart (fun _ : Fin 1 => x) R :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  simpa only [Fintype.prod_unique,pow_one] using finite_product hH hp hr hf hs hz (fun _ => hl)

private theorem updates (hr : 1 ≤ R) (hl : translated x (box (4*R)) ⊆ box (4*L)) :
    Updates betaChi (translated x (box (R-1))) (freeCube L) := by
  have hu : FreeExterior (freeCube L) (translated x (box (4*R))) :=
    FreeExterior.finite hl (exterior 0)
  have hs : neighborhood (translated x (box (R-1))) ⊆ translated x (box (4*R)) :=
    (surround x (R-1)).trans (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))
  exact hu.region hs _ (Finset.Subset.refl _)

theorem finite_pair (hH : 0 < H) (hp : Pin H) (hr : 1 ≤ R)
    (hf : Continuous F) (hs : DependsOn F (box (R-1) : Set Site))
    (hx : translated x (box (4*R)) ⊆ box (4*L))
    (hy : translated y (box (4*R)) ⊆ box (4*L)) (hxy : 16*R < gap x y) :
    |∫ σ, F (StatisticalMechanics.shift x σ) * F (StatisticalMechanics.shift y σ) ∂(freeCube L).toMeasure| ≤
      H^2 * prediction F R ^ 2 := by
  have ht : 16*(R:ℝ) < dist y x := by rw [← gap_cast]; exact_mod_cast hxy
  let z : Fin 2 → Site := ![x,y]
  have hz : Apart z R := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ht.trans_eq (dist_comm _ _)
    · exact ht
    · exact (hij rfl).elim
  have hl (i) : translated (z i) (box (4*R)) ⊆ box (4*L) := by
    fin_cases i
    · exact hx
    · exact hy
  have hb := IsBoundedObservable.of_continuous hf
  have hw := (wall_dependsOn hr hb.1 (hs.mono
    (Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le R 1))))).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hu := finite_product hH hp hr (hb.gibbsAverage _) hw hz hl
  have he := replace_pair (updates hr hx) (updates hr hy)
    (separate (by omega : 2*(R-1)+1 < gap x y))
    (hf.comp (continuous_shift x)) (hf.comp (continuous_shift y))
    (shift_dependsOn hs _) (shift_dependsOn hs _)
  refine (congrArg abs he).trans_le (abs_integral_le_integral_abs.trans ?_)
  rw [prediction_wall hb.1]
  change (∫ σ, |gibbsAverage _ (F ∘ StatisticalMechanics.shift x) σ * gibbsAverage _ (F ∘ StatisticalMechanics.shift y) σ|
    ∂(freeCube L).toMeasure) ≤ _
  rw [← gibbsAverage_shift hb.1,← gibbsAverage_shift hb.1]
  simpa only [Fin.prod_univ_two,z,Matrix.cons_val_zero,Matrix.cons_val_one,
    Function.comp_apply,abs_mul] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
