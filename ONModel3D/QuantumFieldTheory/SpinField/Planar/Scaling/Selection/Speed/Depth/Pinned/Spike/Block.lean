module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Products of nonnegative readings of separated boxes. Both in the full
state and in a large free cube, their mean is bounded by the product of
the means in free cubes, with one constant for every factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Stress.Fixed (IsBoundedObservable exterior)
open Stress.Fixed.Construction (freeCube Apart cubeWall)
open Stress.Fixed.Construction.WallGate

/-- A bounded reading of the box of radius r. -/
structure Local (r : ℕ) (X : SpinConfiguration 2 → ℝ) : Prop where
  bounded : IsBoundedObservable X
  reads : DependsOn X (box r : Set Site)

private theorem family {n r : ℕ} (hr : 2 ≤ r) {x : Fin n → Site} (hd : Apart x r) {A : Finset Site}
    (hA : ∀ i, move (x i) (box (4*r)) ⊆ A) :
    Family A (fun i => move (x i) (box (4*r))) (fun i => move (x i) (box r)) (fun i => move (x i) (cubeWall (4*r))) :=
  ⟨hA,apart_disjoint hd,fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
    fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
    fun _ => (Finset.disjoint_map _).mpr (cube_disjoint (by omega)),
    fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩

/-- One constant for all products of separated readings in the full state. -/
theorem product_state : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)), IsFreeBoundaryState betaChi ν → ∀ (n r : ℕ), 2 ≤ r →
    ∀ x : Fin n → Site, Apart x r → ∀ F : Fin n → SpinConfiguration 2 → ℝ, (∀ i, Local r (F i)) →
      (∫ σ, ∏ i, |F i (StatisticalMechanics.shift (x i) σ)| ∂ν.toMeasure) ≤ C^n * ∏ i, ∫ σ, |F i σ| ∂(freeCube r).toMeasure := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  refine ⟨C,hC,fun ν hν n r hr x hd F hF => ?_⟩
  have hv := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hin : ∀ᶠ m in atTop, ∀ i, move (x i) (box (4*r)) ⊆ box m := eventually_all.mpr fun i => eventually_subset_box _
  have h := limit_estimate (K := Fin n) (Ω := box) (D := fun _ i => move (x i) (box (4*r)))
    (S := fun _ i => move (x i) (box r)) (T := fun _ i => move (x i) (cubeWall (4*r))) (ν := ν)
    NonGaussian.Threshold.betaChi_pos.le (fun m => ⟨0,origin_mem m⟩) (C := fun _ => C) (fun _ => hC) hv
    (A := fun i => (move (x i) (box r) : Set Site)) (μ := fun i => volumeLaw betaChi (move (x i) (box (4*r))) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) (hin.mono fun m hm => family hr hd hm)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => (hc r hr).move_by (x i))
    (F := fun i => F i ∘ StatisticalMechanics.shift (x i)) (fun i => ⟨(hF i).bounded.1.comp (continuous_shift _).measurable,(hF i).bounded.2.imp fun K h σ => h _⟩)
    (fun i => Stress.Fixed.shift_dependsOn (hF i).reads (x i))
  have he (i : Fin n) : (∫ σ, |(F i ∘ StatisticalMechanics.shift (x i)) σ| ∂(volumeLaw betaChi (move (x i) (box (4*r))) 0 (exterior 0)).toMeasure) =
      ∫ σ, |F i σ| ∂(freeCube r).toMeasure := shifted_integral (F := fun σ => |F i σ|) (hF i).bounded.1.abs (x i) _
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

/-- The same bound in a free cube that contains the reference cubes. -/
theorem product_cube : ∃ C : ℝ, 0 < C ∧ ∀ (R n r : ℕ), 2 ≤ r → 2*r ≤ R →
    ∀ x : Fin n → Site, Apart x r → (∀ i, x i ∈ box R) → ∀ F : Fin n → SpinConfiguration 2 → ℝ, (∀ i, Local r (F i)) →
      (∫ σ, ∏ i, |F i (StatisticalMechanics.shift (x i) σ)| ∂(freeCube R).toMeasure) ≤ C^n * ∏ i, ∫ σ, |F i σ| ∂(freeCube r).toMeasure := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  refine ⟨C,hC,fun R n r hr hR x hd hx F hF => ?_⟩
  have hin (i : Fin n) : move (x i) (box (4*r)) ⊆ box (4*R) := fun y hy => by
    rw [← add_sub_cancel (x i) y,mem_move,Pressure.box_mem_iff] at hy
    have h₁ := (Pressure.box_mem_iff _ _).mp (hx i)
    refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
    have h₂ := hy j
    have h₃ := h₁ j
    rw [Pi.sub_apply] at h₂
    push_cast at h₂ ⊢
    omega
  have h := (family hr hd hin).bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0,origin_mem _⟩ (C := fun _ => C) (fun _ => hC)
    (fun i => (hc r hr).move_by (x i)) (F := fun i => F i ∘ StatisticalMechanics.shift (x i))
    (fun i => ⟨(hF i).bounded.1.comp (continuous_shift _).measurable,(hF i).bounded.2.imp fun K h σ => h _⟩)
    (fun i => Stress.Fixed.shift_dependsOn (hF i).reads (x i))
  have he (i : Fin n) : (∫ σ, |(F i ∘ StatisticalMechanics.shift (x i)) σ| ∂(volumeLaw betaChi (move (x i) (box (4*r))) 0 (exterior 0)).toMeasure) =
      ∫ σ, |F i σ| ∂(freeCube r).toMeasure := shifted_integral (F := fun σ => |F i σ|) (hF i).bounded.1.abs (x i) _
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
