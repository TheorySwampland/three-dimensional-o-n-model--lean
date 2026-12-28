module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Simultaneous cuts for the near annular weight

The inner wall of radius `t` is inside its free cube of radius
`4*t`. The other retained component starts immediately outside
radius `32*t`. Its observed shell starts outside radius `64*t`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Construction WallGate
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A r s t m : ℕ}

private def region (t m : ℕ) (b : Bool) : Finset Site :=
  if b then box (4*t) else box m \ box (4*(8*t))

private def observed (t m : ℕ) (b : Bool) : Finset Site :=
  if b then box t else box m \ box (8*(8*t))

private def boundary (t : ℕ) (b : Bool) : Finset Site :=
  if b then cubeWall (4*t) else cubeWall (4*(8*t)+1)

private theorem near_family (ht : 0 < t) (hm : 64*t ≤ m) :
    WallGate.Family (box m) (region t m) (observed t m) (boundary t) := by
  have hd : Disjoint (box (4*t)) (box m \ box (4*(8*t))) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2
      (Cut.box_subset (by omega) hi)
  constructor
  · rintro (_ | _)
    · exact Finset.sdiff_subset
    · exact Cut.box_subset (by omega)
  · rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact hd.symm
    · exact hd
    · exact (h rfl).elim
  · rintro (_ | _)
    · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset (by omega))
    · exact Cut.box_subset (by omega)
  · rintro (_ | _)
    · change cubeWall (4*(8*t) + 1) ⊆ box m \ box (4*(8*t))
      rw [cubeWall, Nat.add_sub_cancel]
      exact Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Finset.Subset.refl _)
    · exact Finset.sdiff_subset
  · rintro (_ | _)
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₁).2 (Cut.box_subset (by omega) (Finset.mem_sdiff.mp h₂).1)
    · exact cube_disjoint ht
  · rintro (_ | _)
    · exact outside_inside _ _
    · exact Finset.inter_subset_left.trans (cube_inside (by omega))

theorem near_bound_of_cost (hA : 1 ≤ A) (ht : 0 < t)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hc : Cost betaChi (box (4*t)) (box t) (cubeWall (4*t)) C)
    (hd : ∀ m : ℕ, 8*(8*t) ≤ m →
      Cost betaChi (box m \ box (4*(8*t))) (box m \ box (8*(8*t)))
        (cubeWall (4*(8*t)+1)) D) :
    InnerBound A (64*t) t (C * D) := by
  intro Y H hY hy hH hh
  let m := 4 * A * (64*t)
  have hm : 64*t ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  let F := fun b : Bool => if b then Y else H
  let B := fun b : Bool => if b then C else D
  have hf : ∀ b, IsBoundedObservable (F b) := by rintro (_ | _); exact hH; exact hY
  have hb : ∀ b, 0 < B b := by rintro (_ | _); exact hD; exact hC
  have hcost : ∀ b, Cost betaChi (region t m b) (observed t m b) (boundary t b) (B b) := by
    rintro (_ | _)
    · exact hd m (by omega)
    · exact hc
  have hs : ∀ b, DependsOn (F b) (observed t m b : Set Site) := by
    rintro (_ | _)
    · refine hh.mono (Finset.coe_subset.mpr ?_)
      change box (2 * (64*t)) \ box (64*t) ⊆ box m \ box (8*(8*t))
      exact Finset.sdiff_subset_sdiff (Cut.box_subset (Nat.mul_le_mul_right _ (by omega)))
        (Cut.box_subset (by omega))
    · exact hy.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have he := (near_family ht hm).bounded_estimate NonGaussian.Threshold.betaChi_pos.le
    ⟨0, origin_mem m⟩ hb hcost hf hs
  have ha : annulus A (64*t) = region t m false := by
    simp only [annulus, region, Bool.false_eq_true, ite_false, m]
    congr 2
    omega
  rw [ha]
  simp only [Fintype.prod_bool, F, B, Bool.false_eq_true, ite_false, ite_true] at he
  rw [mul_assoc (C*D)]
  simpa only [freeLaw, freeCube, m, mul_assoc 4 A] using! he

theorem near_control (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ A : ℕ, 1 ≤ A → InnerBound A (64*t) t C := by
  obtain ⟨C, hC, hc⟩ := cost_inner ht
  obtain ⟨D, hD, hd⟩ := cost_outer ht
  have hg : Tendsto (fun t : ℕ => 8*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hg.eventually hd] with t ht' h A hA
  exact near_bound_of_cost hA (by omega) hC hD (hc t ht') h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
