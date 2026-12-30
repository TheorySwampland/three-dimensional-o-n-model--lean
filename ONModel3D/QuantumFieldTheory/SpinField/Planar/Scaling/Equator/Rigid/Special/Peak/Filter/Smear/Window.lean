module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonnegative smooth curl test on any small ball has a uniform
positive sampled mass even when the lattice radius is not integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Smear

open Filter Set Critical NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {ν : Grid.Law} {ρ c s : ℝ} {f : Point 2 → ℝ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def weight (s : ℝ) (f : Point 2 → ℝ) (z : Site) :=
  (s⁻¹)^3 * f (fun i => (z i:ℝ) / s)

structure Window (s ρ c : ℝ) (f : Point 2 → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ weight s f z
  small : ∀ z, weight s f z ≠ 0 → z ∈ box ⌊ρ*s⌋₊
  mass : c ≤ ∑ z ∈ box ⌊s⌋₊, weight s f z

private theorem norm_point (hs : 0 < s) (z : Site) :
    ‖(fun i => (z i:ℝ) / s : Point 2)‖ = ‖z‖ / s := by
  rw [show (fun i => (z i:ℝ)/s : Point 2) = latticePoint s⁻¹ z from
    funext fun i => by rw [div_eq_inv_mul]; rfl]
  exact (norm_sample_site ⟨s⁻¹,inv_pos.mpr hs⟩ z).trans (div_eq_inv_mul ..).symm

private theorem bound (b : ContDiffBump (0 : Point 2)) (hb : b.rOut < 1) :
    ∃ a > (0 : ℝ), Test (fun x => a • b x) := by
  let φ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  let S (k : ℕ) := SchwartzMap.seminorm ℝ 0 k φ
  let D := (∑ k ∈ Finset.range 6, S k) + 1
  have hs (k) : 0 ≤ S k := apply_nonneg ..
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k _ => hs k) one_pos
  refine ⟨D⁻¹,inv_pos.mpr hD,?_,?_,?_⟩
  · exact b.contDiff.const_smul D⁻¹
  · refine (tsupport_smul_subset_right (fun _ => D⁻¹) b).trans ?_
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball hb
  intro k hk x
  have hl : S k ≤ D :=
    (Finset.single_le_sum (f := S) (fun i _ => hs i)
      (Finset.mem_range.mpr (show k < 6 by omega))).trans (le_add_of_nonneg_right one_pos.le)
  have hd : ContDiffAt ℝ k (⇑b) x := b.contDiff.contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hd,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le,
    inv_mul_le_iff₀ hD,mul_one]
  exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ k x).trans hl

private theorem small_site (hs : 0 < s) (hρ : 0 < ρ) (z : Site)
    (hz : ‖z‖ ≤ ρ*s) : z ∈ box ⌊ρ*s⌋₊ := by
  rw [mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have ht := (norm_le_pi_norm z i).trans hz
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at ht
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,
    Nat.cast_le,Nat.le_floor_iff (mul_pos hρ hs).le]
  exact ht

theorem exists_window (hρ : 0 < ρ) (h₁ : ρ < 1) :
    ∃ f, Test f ∧ ∃ c > (0:ℝ), ∀ s > 0, Window s ρ c f := by
  let b : ContDiffBump (0 : Point 2) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  obtain ⟨a,ha,hf⟩ := bound b h₁
  let g (x : Point 2) := a • b x
  refine ⟨g,hf,(ρ/2)^3*a,by positivity,fun s hs => ?_⟩
  have hp (z) : 0 ≤ weight s g z :=
    mul_nonneg (by positivity) (mul_nonneg ha.le b.nonneg)
  refine ⟨hp,fun z hz => ?_,?_⟩
  · apply small_site hs hρ
    by_contra! h
    have he : b.rOut ≤ dist (fun i => (z i:ℝ) / s) (0 : Point 2) := by
      rw [dist_zero_right,norm_point hs,le_div_iff₀ hs]
      exact h.le
    exact hz (by unfold weight g; rw [b.zero_of_le_dist he,smul_zero,mul_zero])
  let r := ⌊(ρ/2)*s⌋₊
  have hsub : box r ⊆ box ⌊s⌋₊ := by
    have h : r ≤ ⌊s⌋₊ := Nat.floor_mono (mul_le_of_le_one_left hs.le (by linarith))
    exact fun _ hz => mem_box_norm.mpr ((mem_box_norm.mp hz).trans (Nat.cast_le.mpr h))
  have hv (z) (hz : z ∈ box r) : weight s g z = (s⁻¹)^3 * a := by
    have he : (fun i => (z i:ℝ)/s) ∈ Metric.closedBall (0 : Point 2) b.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_point hs,div_le_iff₀ hs]
      exact (mem_box_norm.mp hz).trans (Nat.floor_le (mul_pos (half_pos hρ) hs).le)
    unfold weight g
    rw [b.one_of_mem_closedBall he,smul_eq_mul,mul_one]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hp z)
  rw [Finset.sum_congr rfl hv,Finset.sum_const,nsmul_eq_mul,box_card]
  push_cast
  rw [← mul_assoc,← mul_pow,← div_eq_mul_inv]
  have ht : ρ / 2 ≤ (2*(r:ℝ)+1) / s := by
    rw [le_div_iff₀ hs]
    linarith only [Nat.lt_floor_add_one ((ρ/2)*s),Nat.cast_nonneg (α := ℝ) r]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hρ).le ht _) ha.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Smear
end
