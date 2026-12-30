module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Root
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing the remote part of the second hole perturbs the reference
root by an arbitrarily small amount at the scale of the embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Critical (Spacing Vanishing)
open Equator
open Equator.Loop.Time.Light
open Equator.Plane (sample data block layer place)
open Equator.Prior (flat)
open Equator.Prior.Square (shannon flat_box)
open Equator.Arm.Opening
open Stress.Fixed.Construction.Displacement
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Law (bits root)
open Planar.Recovery.Plane.Hole.Reduce (radius radius_tendsto)
open UniqueCFT.Entropy (cmi)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}

open Planar.Recovery.Plane.Contact (planePosition)

variable {X Y : Set ℂ}

private theorem location_bound (ha : Vanishing a) (hb : Bornology.IsBounded X) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ i in atTop, ∀ n, flat (Planar.Recovery.Plane.Arm.Collar.sites a X i n) ⊆ move 0 (box (N * radius a i)) := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  obtain ⟨K,hK⟩ := exists_nat_ge C
  refine ⟨2*(K+1),Nat.mul_pos (by decide) (Nat.succ_pos _),?_⟩
  filter_upwards [(radius_tendsto ha).eventually_ge_atTop 1] with i hi n x hx
  obtain ⟨y,hy,rfl⟩ := Guard.flat_mem.mp hx
  have h₁ : (1:ℝ) ≤ radius a i := by exact_mod_cast hi
  have h₂ : (a i).val⁻¹ ≤ 2*(radius a i : ℝ) := by
    have h : (a i).val⁻¹ < (radius a i : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,h₁]
  have hk : ‖planePosition (a i) y‖ ≤ (K:ℝ)+1 := by
    exact ((hC _ (Finset.mem_filter.mp hy).2).trans hK).trans (le_add_of_nonneg_right zero_le_one)
  refine Guard.mem_cube.mpr ?_
  rw [sub_zero]
  refine (Planar.Recovery.Plane.Arm.Collar.place_bounded _ _ (add_nonneg (Nat.cast_nonneg K) zero_le_one) hk).trans ?_
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left h₂ (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans_eq ?_
  push_cast
  ring

private theorem remote_information (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hb : Bornology.IsBounded X) (hd : Disjoint X Y)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ B : Set ℂ, (∀ y ∈ Y \ B, (m:ℝ) < ‖y‖) →
      ∀ᶠ p in mesh U, cmi (shannon (data (sample p.2.1))) (bits a X p)
        (Patch.total p \ (bits a X p ∪ bits a Y p)) (bits a Y p \ bits a B p) ≤ ε := by
  obtain ⟨N,hN,hp⟩ := location_bound ha hb
  obtain ⟨M,hM⟩ := volume_bound hν hN (half_pos hε)
  refine ⟨2*M,fun B hB => eventually_mesh.mpr ?_⟩
  filter_upwards [hp.filter_mono hu, ((radius_tendsto ha).eventually hM).filter_mono hu] with i hi hk
  filter_upwards [hk] with n hn
  let P := Planar.Recovery.Plane.Arm.Collar.sites a X i n
  let A := Planar.Recovery.Plane.Arm.Collar.sites a Y i n
  let J := layer n \ (P ∪ A)
  let Q := A \ Planar.Recovery.Plane.Arm.Collar.sites a B i n
  have hp' : P ⊆ layer n := Finset.filter_subset _ _
  have hj : J ⊆ layer n := Finset.sdiff_subset
  have hq : Q ⊆ layer n := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have he : Disjoint (flat Q) (move 0 (box (M * radius a i))) := by
    refine Finset.disjoint_left.mpr fun _ hx h => ?_
    obtain ⟨y,hy,rfl⟩ := Guard.flat_mem.mp hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h₁
    have h₅ := hB (planePosition (a i) y) ⟨h₄,fun hy' => h₂ (Finset.mem_filter.mpr ⟨h₃,hy'⟩)⟩
    exact h₅.not_ge (Planar.Recovery.Plane.Footprint.Exterior.Remote.norm_position_le a i M h)
  have h := hn (flat J) (flat P) (flat Q) (Guard.flat_flat J) (flat_box hj) (hi n) (flat_box hq) he
  have hjp : Disjoint J P := Finset.disjoint_left.mpr fun _ hh hp'' =>
    (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_left _ hp'')
  have hjq : Disjoint (J ∪ P) Q := by
    refine Finset.disjoint_left.mpr fun y hy hq' => ?_
    have hy' : y ∈ A := (Finset.mem_sdiff.mp hq').1
    rcases Finset.mem_union.mp hy with hj'|hp''
    · exact (Finset.mem_sdiff.mp hj').2 (Finset.mem_union_right _ hy')
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hp'').2 (Finset.mem_filter.mp hy').2
  filter_upwards [digit_cost hj hp' hq hjp hjq (h.trans_lt (half_lt_self hε))] with k hcost
  have hr (T : Set ℂ) : block k (Planar.Recovery.Plane.Arm.Collar.sites a T i n) = bits a T (i,n,k) :=
    Planar.Recovery.Plane.Arm.Collar.sites_bits a T (i,n,k)
  simp only [P,J,A,Q,Plane.block_sdiff,Plane.block_union,hr] at hcost
  exact hcost

theorem root_distance (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hb : Bornology.IsBounded X) (hd : Disjoint X Y)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ B : Set ℂ, ∀ h : B ⊆ Y, (∀ y ∈ Y \ B, (m:ℝ) < ‖y‖) →
      dist (Ultra.vector V (root a X B (hd.mono_right h))) (Ultra.vector V (root a X Y hd)) < ε := by
  obtain ⟨m,hm⟩ := remote_information hν ha hb hd hu (sq_pos_of_pos (half_pos hε))
  refine ⟨m,fun B h hh => ?_⟩
  rw [dist_eq_norm,← map_sub]
  refine lt_of_le_of_lt (le_of_tendsto (Ultra.norm_vector V _) ?_) (half_lt_self hε)
  filter_upwards [(hm B hh).filter_mono hv] with p hp
  exact le_of_sq_le_sq ((root_error a p h hd).trans hp) (half_pos hε).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
