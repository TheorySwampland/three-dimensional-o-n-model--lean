module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Enlarge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Move only the orthogonal remainder of each piece to the common
sphere. Its dilation bound uses exponent three and the weighted slice
sum is taken once on the original regular potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}

open Stress
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow UnitRadius band_invariant flow_symm)
open Meet.Reading.Orbit renaming weight → layerWeight

private theorem high_flow (s : Radial.System Q Δ) {t : ℝ} (ht : UnitRadius t) (x : space Q Δ) :
    let _ := s.finite 3
    let P := (band Q Δ).starProjection
    let T := flow (magneticExtension (normalizedKernel Q)) Δ t
    ‖T x - P (T x)‖ ≤ t^3 * ‖x‖ := by
  intro _ P T
  have he : P (T x) = T (P x) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (band_invariant s.geometry.conformal s.geometry.bounded ht 3 _
        ((band Q Δ).starProjection_apply_mem x)) ?_
    intro w hw
    unfold T
    rw [← map_sub,flow_symm s.geometry.conformal s.geometry.bounded ht]
    exact (band Q Δ).starProjection_inner_eq_zero _ _
      (band_invariant s.geometry.conformal s.geometry.bounded ht 3 _ hw)
  have hnorm : ‖x - P x‖ ≤ ‖x‖ := by
    simpa only [P,Submodule.starProjection_orthogonal_val] using
      ((band Q Δ)ᗮ).norm_starProjection_apply_le x
  rw [he,← map_sub]
  have hdecay := Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    (by norm_num : (0:ℝ) ≤ 3) ht ((band Q Δ).sub_starProjection_mem_orthogonal x)
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at hdecay
  exact hdecay.trans (mul_le_mul_of_nonneg_left hnorm (pow_nonneg ht.1.le _))

theorem high_bound (x : regular v.fixed) :
    let _ := v.system.finite 3
    ∃ C ≥ (0:ℝ), ∀ (N : ℕ) (f : (↥(box N) → A) → ℝ),
      (∑ n ∈ Finset.range (N+1), (piece x n).val) =
        (Hilbert.tests v.q).expand (box N) f →
      let X := (v.cylinder f).read v.system
      ((N:ℝ)+1)^3 * ‖X - (band Q Δ).starProjection X‖ ≤ C := by
  intro
  let g (n : ℕ) := layerWeight 3 n * ‖(piece x n).val‖
  have hs : Summable g := Meet.Restart.Layer.slice_summable v.fixed x 3
  have h₀ (n) : 0 ≤ g n := mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _)
  refine ⟨∑' n, g n,tsum_nonneg h₀,?_⟩
  intro N f hf
  dsimp only
  choose a ha using fun n => v.representative (piece x n) (piece_local x n)
  let Y (n : ℕ) := (v.cylinder (a n)).read v.system
  let t (n : ℕ) := (Model.ball n).val/(Model.ball N).val
  let P := (band Q Δ).starProjection
  change ((N:ℝ)+1)^3 * ‖(v.cylinder f).read v.system -
    P ((v.cylinder f).read v.system)‖ ≤ _
  rw [enlarge v x f hf a ha,map_sum,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (hs.sum_le_tsum _ fun n _ => h₀ n)
  intro n hn
  have ht : UnitRadius (t n) := by
    refine ⟨div_pos (Model.ball n).property (Model.ball N).property,
      (div_le_one (Model.ball N).property).mpr ?_⟩
    change 2*((n:ℝ)+1) ≤ 2*((N:ℝ)+1)
    linarith only [show (n:ℝ) ≤ N by exact_mod_cast Finset.mem_range_succ_iff.mp hn]
  have hv : ‖Y n‖ ≤ ‖(piece x n).val‖ := (cylinder_bound (v := v) (a n)).trans_eq
    (congrArg norm (ha n).symm)
  have ht' : ((N:ℝ)+1)^3 * (t n)^3 = layerWeight 3 n := by
    change ((N:ℝ)+1)^3 * (2*((n:ℝ)+1)/(2*((N:ℝ)+1)))^3 = ((n:ℝ)+1)^3
    rw [← mul_pow]
    congr 1
    field_simp
  refine (mul_le_mul_of_nonneg_left (high_flow v.system ht (Y n)) (by positivity)).trans ?_
  rw [← mul_assoc,ht']
  exact mul_le_mul_of_nonneg_left hv (zero_le_one.trans (Orbit.weight_one ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
