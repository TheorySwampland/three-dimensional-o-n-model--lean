module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Tactic.Linarith

/-! Every patch centered on the scaled unit shell, including the layer
needed for its Gibbs update, avoids the inner cube and the axial sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress (position)
open Stress.Fixed.Gap.Visitor (unitShell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

def patch (a : Spacing) (s : ℝ) (u : Point 2) : Finset Site :=
  move (Collision.cell a (s • u)) (box (innerRadius a s))

private theorem origin_box (k : ℕ) : move 0 (box k) = box k := by
  ext x
  simpa using mem_move (Λ := box k) 0 x

private theorem shell_patch_at (a : Spacing) {r s : ℝ}
    (hs : 0 < s) (hsr : s < min r 1 / 8) (ha : a.val ≤ s / 16)
    {u : Point 2} (hu : u ∈ unitShell) :
    let k := innerRadius a s
    let T := patch a s u
    neighborhood T ⊆ move 0 (box (64 * k)) ∧
      Disjoint (neighborhood T) (move 0 (box k)) ∧ (0 : Site) ∉ T ∧
      Collision.cell a (axisPoint r) ∉ T ∧ Collision.cell a (axisPoint 1) ∉ T := by
  let k := innerRadius a s
  let T := patch a s u
  let c := Collision.cell a (s • u)
  have hdiv : 0 < (8 : ℝ) * a.val := mul_pos (by norm_num) a.property
  have hk₁ : a.val * k ≤ s / 8 := by
    have hf : (k : ℝ) ≤ s / (8 * a.val) := Nat.floor_le (div_nonneg hs.le hdiv.le)
    have hh := (le_div_iff₀ hdiv).mp hf
    nlinarith only [hh]
  have hk₂ : 4 * s ≤ a.val * (64 * (k : ℝ)) := by
    have hf : s / (8 * a.val) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh := (div_lt_iff₀ hdiv).mp hf
    nlinarith only [ha,hh]
  have hnear {w : Site} (hw : w ∈ neighborhood T) : dist (position a w) (s • u) ≤ s / 4 := by
    have hsub : neighborhood T ⊆ move c (box (k + 1)) :=
      (XY.Current.Packing.neighborhood_move_subset c _).trans
        (Finset.map_subset_map.mpr (Activation.neighborhood_box k))
    have hb : w - c ∈ box (k + 1) := (mem_move c (w - c)).mp (by
      rw [add_comm c, sub_add_cancel]
      exact hsub hw)
    have hd : dist (position a w) (position a c) ≤ a.val * ((k : ℝ) + 1) := by
      change dist (latticePoint a.val w) (latticePoint a.val c) ≤ _
      rw [dist_sample_site, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_add, Nat.cast_one] using mem_box_norm.mp hb) a.property.le
    have hc : dist (position a c) (s • u) ≤ a.val := Collision.rounded_dist a (s • u)
    exact (dist_triangle (position a w) (position a c) (s • u)).trans (by nlinarith only [hd,hc,hk₁,ha])
  have hu₁ : s / 2 ≤ ‖s • u‖ := by
    have hlow : 1 ≤ Critical.Interaction.radius u := hu.1
    have hrad := hlow.trans (Collision.Ring.radius_le_two_norm u)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith only [mul_le_mul_of_nonneg_left hrad hs.le]
  have hu₂ : ‖s • u‖ ≤ 2 * s := by
    have hhigh : Critical.Interaction.radius u ≤ 2 := hu.2
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    simpa only [mul_comm s 2] using
      mul_le_mul_of_nonneg_left ((Collision.norm_le_radius u).trans hhigh) hs.le
  have hnorm {w : Site} (hw : w ∈ neighborhood T) :
      s / 4 ≤ ‖position a w‖ ∧ ‖position a w‖ ≤ 9 * s / 4 := by
    have hd := hnear hw
    rw [dist_eq_norm] at hd
    have hlow := norm_le_norm_sub_add (s • u) (position a w)
    rw [norm_sub_rev] at hlow
    constructor
    · linarith only [hlow,hd,hu₁]
    · linarith only [norm_le_norm_sub_add (position a w) (s • u),hd,hu₂]
  have hoff {t : ℝ} (ht : 3 * s < t) : Collision.cell a (axisPoint t) ∉ T := by
    intro hm
    have hupp := (hnorm (subset_neighborhood T hm)).2
    have hd := Collision.rounded_dist a (axisPoint t)
    change dist (position a (Collision.cell a (axisPoint t))) (axisPoint t) ≤ a.val at hd
    rw [dist_eq_norm, norm_sub_rev] at hd
    have he := norm_le_norm_sub_add (axisPoint t) (position a (Collision.cell a (axisPoint t)))
    have ht' : ‖axisPoint t‖ = t := by
      rw [axisPoint, Pi.norm_single, Real.norm_of_nonneg (by linarith only [hs,ht])]
    linarith only [he,hd,ha,hupp,ht',ht,hs]
  change neighborhood T ⊆ move 0 (box (64 * k)) ∧
    Disjoint (neighborhood T) (move 0 (box k)) ∧ (0 : Site) ∉ T ∧
    Collision.cell a (axisPoint r) ∉ T ∧ Collision.cell a (axisPoint 1) ∉ T
  refine ⟨?_, ?_, ?_, hoff ?_, hoff ?_⟩
  · rw [origin_box]
    intro w hw
    have hp : ‖position a w‖ = a.val * ‖w‖ := norm_sample_site a w
    apply mem_box_norm.mpr
    apply le_of_mul_le_mul_left _ a.property
    push_cast
    rw [← hp]
    linarith only [(hnorm hw).2,hk₂,hs]
  · rw [origin_box]
    refine Finset.disjoint_left.mpr fun w hw hbox => ?_
    have hp : ‖position a w‖ = a.val * ‖w‖ := norm_sample_site a w
    have hle : ‖position a w‖ ≤ s / 8 := by
      rw [hp]
      exact (mul_le_mul_of_nonneg_left (mem_box_norm.mp hbox) a.property.le).trans hk₁
    linarith only [(hnorm hw).1,hle,hs]
  · intro hz
    have he : ‖position a 0‖ = 0 := by
      change ‖latticePoint a.val 0‖ = 0
      rw [norm_sample_site, norm_zero, mul_zero]
    linarith only [(hnorm (subset_neighborhood T hz)).1,he,hs]
  · linarith only [hsr, min_le_left r 1,hs]
  · linarith only [hsr, min_le_right r 1,hs]

theorem shell_patch {r : ℝ} (hr : 0 < r) {a : ℕ → Spacing} (ha : Vanishing a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u ∈ unitShell, ∀ᶠ n in atTop,
      let k := innerRadius (a n) s
      let T := patch (a n) s u
      neighborhood T ⊆ move 0 (box (64 * k)) ∧
        Disjoint (neighborhood T) (move 0 (box k)) ∧ (0 : Site) ∉ T ∧
        Collision.cell (a n) (axisPoint r) ∉ T ∧ Collision.cell (a n) (axisPoint 1) ∉ T := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min r 1 / 8 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos (lt_min hr zero_lt_one) (by norm_num)))
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hpos,hsmall] with s hs hsr u hu
  exact (Tendsto.eventually_le_const (div_pos hs (by norm_num) : 0 < s / 16) ha).mono
    fun n hn => shell_patch_at (a n) hs hsr hn hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
