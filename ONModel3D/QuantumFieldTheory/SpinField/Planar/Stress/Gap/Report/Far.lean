module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Restoring the exterior from bounded cylinder twist

The observed far shell extends through half the radius of the
finite-volume cube. Covering its source by separated patches reduces
the estimate to an ordinary cylinder bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Construction WallGate
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A r s t m : ℕ}

private theorem outer_family (hs : 0 < s) (hm : 4 * s ≤ m) :
    WallGate.Family (box m) (fun _ : Unit => box (4 * s)) (fun _ => box (2 * s))
      (fun _ => cubeWall (4 * s)) := by
  refine ⟨fun _ => Cut.box_subset hm, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ => Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
    fun _ => Finset.disjoint_left.mpr ?_,
    fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  exact fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (Cut.box_subset (by omega) hx)

theorem outer_bound_of_cost (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s)
    {C : ℝ} (hC : 0 < C)
    (hc : Cost betaChi (box (4 * s)) (box (2 * s)) (cubeWall (4 * s)) C) :
    OuterBound ν s C := by
  intro X hX hx
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hh := limit_estimate (K := Unit) (β := betaChi) (Ω := box)
    (D := fun _ _ => box (4*s)) (S := fun _ _ => box (2*s))
    (T := fun _ _ => cubeWall (4*s)) (μ := fun _ => freeCube s)
    (A := fun _ => (shell s : Set Site)) (C := fun _ => C) (F := fun _ => X)
    NonGaussian.Threshold.betaChi_pos.le (fun m => ⟨0, origin_mem m⟩) (fun _ => hC)
    ht (fun _ => tendsto_const_nhds)
    ((eventually_ge_atTop _).mono fun _ hm => outer_family hs hm)
    (Eventually.of_forall fun _ _ _ hx => (Finset.mem_sdiff.mp hx.1).1)
    (Eventually.of_forall fun _ _ => hc) (fun _ => hX) (fun _ => hx)
  simpa only [Fintype.prod_unique, freeCube] using! hh

theorem outer_control (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 5 ≤ s → OuterBound ν s C := by
  obtain ⟨C, _, hc⟩ := Angle.uniformCross_ratio ht (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨Real.exp (2*C), Real.exp_pos _, fun s hs => ?_⟩
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  apply outer_bound_of_cost hν (by omega) (Real.exp_pos _)
  have hw := hc s hs' 0 (box (4*s)) (box (2*s)) (cubeWall (4*s))
  refine (hw ?_ ?_).cost ((outer_family (s := s) (by omega) le_rfl).disjoint ())
  · intro x hx
    simpa only [sub_zero, Nat.cast_mul, Nat.cast_ofNat] using mem_box_norm.mp hx
  · intro x hx y hy
    have hx' := mem_box_norm.mp hx
    have hy' := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hy).2)
    rw [Nat.cast_sub (by omega : 1 ≤ 4*s)] at hy'
    push_cast at hx' hy'
    have h := norm_sub_norm_le y x
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
