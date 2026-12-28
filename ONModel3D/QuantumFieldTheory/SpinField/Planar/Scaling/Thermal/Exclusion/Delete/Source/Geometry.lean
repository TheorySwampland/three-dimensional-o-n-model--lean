module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Survivor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The two true walls are separated from their respective cuts by
a fixed proportion. Only the smaller integer radius needs to grow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology
open Single (depth)
open Thermal.Ring (inner)

variable {B K n : ℕ} {p : Wall.Pair}

theorem eventually_large (hB : 8 < B) (hK : 256 ≤ K) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ depth B K n true := by
  have hi := Ring.inner_pos hB hK
  exact (tendsto_nat_floor_mul_atTop _ (by positivity :
    0 < inner B K / (8 * B : ℝ))).eventually (eventually_ge_atTop 4)

theorem outer_large (hg : Wall.Geometry p B K n) : 4 ≤ depth B K n false := by
  change 4 ≤ 16 * B * n
  rw [mul_assoc]
  have := Single.large_product hg
  omega

theorem rim_near (hg : Wall.Geometry p B K n) (hr : 4 ≤ depth B K n true) :
    (Wall.rim p.A : Set Site) ⊆ far (depth B K n true) := by
  have ht := Ring.inner_pos hg.collar hg.size
  have hl : 2 * depth B K n true ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ inner B K / (4 * B : ℝ) * n)).mpr
    rw [Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (⌊inner B K / (8 * B : ℝ) * n⌋₊ : ℝ) ≤ _
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_of_eq (by ring)
  have hm : 3 * depth B K n true ≤ 2 * Wall.small B K n := by
    unfold Wall.small
    omega
  intro x hx
  have hn := (Finset.mem_sdiff.mp hx).2
  rw [hg.near, Critical.mem_box_norm] at hn
  change 3 * (depth B K n true : ℝ) ≤ 2 * ‖x‖
  exact (show 3 * (depth B K n true : ℝ) ≤ 2 * (Wall.small B K n : ℝ) by
    exact_mod_cast hm).trans (mul_le_mul_of_nonneg_left (not_le.mp hn).le (by norm_num))

theorem rim_far (hg : Wall.Geometry p B K n) :
    Wall.rim p.D ⊆ box (depth B K n false / 2) := by
  rw [hg.far]
  refine Finset.sdiff_subset.trans ((Critical.Activation.neighborhood_box _).trans
    (Critical.Cut.box_subset ?_))
  change 4 * B * n - 1 + 1 ≤ 16 * B * n / 2
  rw [mul_assoc, mul_assoc]
  have := Single.large_product hg
  omega

theorem second (B K n : ℕ) :
    density (depth B K n false) = Cover.density (Cover.second B n) :=
  congrArg Cover.density (Single.second_bonds B K n)

theorem density_free {r : ℕ} {H : Wall.Observable}
    (hd : DependsOn H (box (r / 2) : Set Site)) :
    (∫ σ, density r σ * H σ ∂vacuum) = ∫ σ, H σ ∂free r := by
  have he := Door.integral_cut_free free_at_chi H.continuous
    (hd.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (Nat.div_le_self r 2))))
    (H := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one,Door.integral_factor] at he
  simp_rw [mul_comm _ (H _)]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
