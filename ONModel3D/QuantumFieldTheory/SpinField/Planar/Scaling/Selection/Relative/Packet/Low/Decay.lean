module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact tail gives one power bound at every displacement and,
away from finitely many sites, a positive lower bound of the same
order when the leading vector is nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (pair)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Meet.Restart.Layer (slice_summable slice_hasSum)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem power_change (h₀ : 0 ≤ d) (hd : d < 3) {i : Site} (hi : 1 ≤ ‖i‖) :
    (1+‖i‖)^(2*d) ≤ (2:ℝ)^6 * radius (embed i)^(2*d) ∧
      radius (embed i)^(2*d) ≤ (2:ℝ)^6 * (1+‖i‖)^(2*d) := by
  have h₁ : ‖i‖ ≤ radius (embed i) := (embed_norm i).symm.le.trans (Collision.norm_le_radius _)
  have h₂ : radius (embed i) ≤ 2*‖i‖ :=
    (Collision.Ring.radius_le_two_norm _).trans_eq (by rw [embed_norm])
  have hb : 0 ≤ radius (embed i) := (norm_nonneg i).trans h₁
  have hp : (2:ℝ)^(2*d) ≤ (2:ℝ)^6 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show 2*d ≤ ((6:ℕ):ℝ) by push_cast; linarith only [hd])).trans_eq ?_
    exact Real.rpow_natCast _ _
  have h₃ : 0 ≤ 2*d := by linarith only [h₀]
  constructor
  · refine (Real.rpow_le_rpow (by positivity)
      (show 1+‖i‖ ≤ 2*radius (embed i) by linarith only [h₁,hi]) h₃).trans ?_
    rw [Real.mul_rpow zero_le_two hb]
    exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hb _)
  refine (Real.rpow_le_rpow hb
    (show radius (embed i) ≤ 2*(1+‖i‖) by linarith only [h₂]) h₃).trans ?_
  rw [Real.mul_rpow zero_le_two (by positivity)]
  exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (by positivity) _)

theorem Leading.decay (h : Leading v x d z) (h₀ : 0 ≤ d) (hd : d < 3)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z) :
    ∃ C ≥ (0:ℝ), ∀ i, |pair v x x i| ≤ C * (1+‖i‖)^(-(2*d)) := by
  have ht := (h.correlation h₀ hd he hj a).abs.eventually
    (gt_mem_nhds (show |‖z‖^2| < |‖z‖^2|+1 from lt_add_one _))
  have hs := ht.and (norm_top.eventually (eventually_ge_atTop 1))
  let V := (eventually_cofinite.mp hs).toFinset
  let g (i : Site) := (1+‖i‖)^(2*d) * |pair v x x i|
  have hg (i) : 0 ≤ g i := by unfold g; positivity
  let C := (2:ℝ)^6*(|‖z‖^2|+1) + ∑ i ∈ V, g i
  have hC : 0 ≤ C := add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg i)
  refine ⟨C,hC,fun i => ?_⟩
  suffices hi : g i ≤ C by
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀' (by positivity)]
    exact hi
  by_cases hi : i ∈ V
  · exact (Finset.single_le_sum (f := g) (fun j _ => hg j) hi).trans
      (le_add_of_nonneg_left (by positivity))
  simp only [V,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hi
  obtain ⟨h₁,h₂⟩ := hi
  have h₃ : 0 ≤ radius (embed i)^(2*d) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [abs_mul,abs_of_nonneg h₃] at h₁
  refine ((mul_le_mul_of_nonneg_right (power_change h₀ hd h₂).1 (abs_nonneg _)).trans ?_).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg i))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁.le (by positivity)

theorem Leading.positive (h : Leading v x d z) (h₀ : 0 ≤ d) (hd : d < 3)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z) (hz : z ≠ 0) :
    ∃ c > (0:ℝ), ∀ᶠ i in cofinite, c * (1+‖i‖)^(-(2*d)) ≤ pair v x x i := by
  have hp : 0 < ‖z‖^2 := by positivity
  refine ⟨‖z‖^2/2/2^6,by positivity,?_⟩
  filter_upwards [(h.correlation h₀ hd he hj a).eventually (lt_mem_nhds (half_lt_self hp)),
    norm_top.eventually (eventually_ge_atTop 1)] with i h₁ h₂
  have hb : 0 < (1+‖i‖)^(2*d) := Real.rpow_pos_of_pos (by positivity) _
  have hr : 0 < radius (embed i)^(2*d) :=
    (div_pos hb (by norm_num : (0:ℝ) < 2^6)).trans_le
      ((div_le_iff₀' (by norm_num)).mpr (power_change h₀ hd h₂).1)
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_le_iff₀ hb]
  have hq : 0 < pair v x x i := (mul_pos_iff_of_pos_left hr).mp ((half_pos hp).trans h₁)
  have ht := mul_le_mul_of_nonneg_right (power_change h₀ hd h₂).2 hq.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
