module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Definition
import Mathlib.Tactic.Linarith

/-! The two translated update boxes stay in the parent cube.
Their one-step neighborhoods are separated by the gap between the two test supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical MeasureTheory Filter NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Rigid (Measured)
open NonGaussian.Threshold (twoPoint_nonneg twoPoint_neg)
open Stress.Fixed.Shell
open Critical.Interaction
open Thermal.Infrared.Correlation (bump_range)
open Thermal.Dose (arm arm_translate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open QFTInfra.Foundation
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.Germ
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {s : ℕ}

def patch (s : ℕ) (x : Site) := move x (box (s/4096-1))

theorem patch_geometry (hs : 0 < s) (hs' : 4096 ≤ s)
    {p : Site × Site} (hp : p ∈ supportPair (reciprocal s hs) seed_windows.inner.admissible) :
    patch s p.1 ⊆ box (s/4) ∧ patch s p.2 ⊆ box (s/4) ∧
      Disjoint (neighborhood (patch s p.1)) (patch s p.2) := by
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
  have hx := (bump_range (by norm_num : (0:ℝ) ≤ 8/256)
    (subset_closure ((mem_sites _ _).mp hp))).2
  have hy := bump_range (by norm_num : (0:ℝ) ≤ 11/256)
    (subset_closure ((mem_sites _ _).mp hq))
  rw [PhaseDiagram.Decay.Flat.norm_latticePoint (reciprocal s hs).property.le,dist_zero_right] at hx hy
  change (s:ℝ)⁻¹ * ‖p.1‖ ≤ _ at hx
  change _ ≤ (s:ℝ)⁻¹ * ‖p.2‖ ∧ (s:ℝ)⁻¹ * ‖p.2‖ ≤ _ at hy
  have hx' := (inv_mul_le_iff₀ (Nat.cast_pos.mpr hs)).mp hx
  have hy' := (inv_mul_le_iff₀ (Nat.cast_pos.mpr hs)).mp hy.2
  have hy₀ := (le_inv_mul_iff₀ (Nat.cast_pos.mpr hs)).mp hy.1
  have hs₀ : (8192:ℝ) ≤ 2*s := by exact_mod_cast (show 8192 ≤ 2*s by omega)
  have hu : 4096 * ((s/4096:ℕ):ℝ) ≤ s := by exact_mod_cast Nat.mul_div_le s 4096
  have hg : s/8 + (s/4096-1) ≤ s/4 := by omega
  have hl : (s:ℝ) < 8 * ↑(s/8 : ℕ) + 8 := by exact_mod_cast (by omega : s < 8*(s/8)+8)
  have mv {x y : Site} {D : Finset Site} (hy : y ∈ move x D) : y - x ∈ D := by
    simpa using (mem_move x (y-x)).mp (by simpa using hy)
  refine ⟨Arm.move_subset (mem_box_norm.mpr ?_) hg,Arm.move_subset (mem_box_norm.mpr ?_) hg,?_⟩
  · linarith only [hx',hl,hs₀]
  · linarith only [hy',hl,hs₀]
  apply Finset.disjoint_left.mpr
  intro y h₁ h₂
  have hv := XY.Current.Packing.neighborhood_move_subset _ _ h₁
  have hₐ := mem_box_norm.mp (Activation.neighborhood_box _ (mv hv))
  have hᵦ := mem_box_norm.mp (mv h₂)
  have hε := norm_sub_norm_le p.2 p.1
  have he := norm_sub_le (y-p.1) (y-p.2)
  rw [sub_sub_sub_cancel_left] at he
  have hN : ((s/4096 - 1 + 1 : ℕ):ℝ) = (s/4096 : ℕ) :=
    by exact_mod_cast (show s/4096-1+1 = s/4096 by omega)
  rw [hN] at hₐ
  have hm : ((s/4096-1 : ℕ):ℝ) ≤ (s/4096:ℕ) := Nat.cast_le.mpr (by omega)
  linarith only [hm,hₐ,hᵦ,hε,he,hx',hy₀,hu,hs₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
