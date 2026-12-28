module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Screen

/-! Pass from periodic cubes to the true thermodynamic transverse row.
Only finite sums are passed through the limit, so no unproved
exponential integrability is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Current.Field (magnet)
open FixedCenter.Large.Response (level)
open StatisticalMechanics.Susceptibility hiding boxSum
open scoped Topology

variable {h a C δ : ℝ} {L t : ℕ}

theorem term_limit (hh : 0 < h) (x : Site) (a : ℝ) :
    Tendsto (fun P : Side => term P h a (project P x)) atTop (𝓝 (weighted h a x)) := by
  refine ((Kernel.tendsto_torus (N := 2) (i := 0) (j := 1) (by decide) betaChi_pos hh x).mul
    (tendsto_const_nhds (x := weight a (Decay.Radial.rad x)))).congr' ?_
  filter_upwards [Kernel.eventually_lift_project x] with P hp
  rw [term,radius,hp]

theorem magnet_limit (hh : 0 < h) :
    Tendsto (fun P : Side => level (N := 2) betaChi (project P) 0 h) atTop (𝓝 (magnet h)) :=
  Kernel.tendsto_magnetization (by decide) betaChi_pos hh 0

theorem row_limit (hh : 0 < h)
    (hu : ∀ᶠ P : Side in atTop, h * ∑ z, term P h a z ≤
      3 * level (N := 2) betaChi (project P) 0 h) :
    Summable (weighted h a) ∧ h * (∑' x, weighted h a x) ≤ 3 * magnet h := by
  have ht (S : Finset Site) : ∑ x ∈ S, weighted h a x ≤ 3 * magnet h / h := by
    rw [le_div_iff₀' hh]
    refine le_of_tendsto_of_tendsto ((tendsto_finsetSum S
      (fun x _ => term_limit hh x a)).const_mul h) ((magnet_limit hh).const_mul 3) ?_
    filter_upwards [hu, Kernel.eventually_injOn S] with P hp hi
    refine le_trans ?_ hp
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [← Finset.sum_image hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
      mul_nonneg (Kernel.torus_nonneg (by decide) betaChi_pos.le z) (weight_pos _ _).le
  have hs := summable_of_sum_le (f := weighted h a)
    (fun x => mul_nonneg (Kernel.nonneg (by decide) (by decide) betaChi_pos hh x)
      (Real.exp_pos _).le) ht
  exact ⟨hs, (le_div_iff₀' hh).mp (le_of_tendsto' hs.hasSum ht)⟩

theorem of_local (hh : 0 < h) (ht : 1 ≤ t)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hb : δ * cost (L+2) ≤ 1/2)
    (hl : ∀ᶠ P : Side in atTop, localBound P hh.le t L C δ) :
    Summable (weighted h (rate (L+2) C / t)) ∧
      h * (∑' x, weighted h (rate (L+2) C / t) x) ≤ 3 * magnet h := by
  apply row_limit hh
  filter_upwards [hl, Kernel.tendsto_side.eventually (eventually_gt_atTop (2*t))] with P hp hu
  exact periodic_bound hh.le ht hu hC hδ hb hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
