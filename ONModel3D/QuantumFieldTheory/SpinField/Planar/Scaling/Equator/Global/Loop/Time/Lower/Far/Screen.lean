module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Wire
import Mathlib.Tactic.Positivity

/-! The coupled compression commutes with both visible sides and preserves near-window coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Far

open Matrix Light.Wave
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem first_star (Y : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    star (first Y) = first (star Y) := by
  rw [first,first,star_rows,map_star]

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem second_star (Y : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    star (second Y) = second (star Y) := by
  rw [second,second,← map_star,star_tensor,star_one,
    map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm]

variable (v : Space (I × J) K) (hv : ‖v‖ = 1) (W : Matrix (K × K) (K × K) ℂ)

theorem wired_link : Wired v W (link v hv W) := by
  intro x i j k i' j' k'
  rw [link_apply]
  rfl

variable {v W} {L : Space (I × J) K →L[ℂ] Space ((I × J) × K) ((I × J) × K)}
    {Y : Space (I × J) K →L[ℂ] Space (I × J) K}

theorem Wired.west_clip (h : Wired v W L) (X : Matrix I I ℂ)
    (hy : Commute Y (Light.Wave.west J K X)) :
    Commute (clip L (first Y)) (Light.Wave.west J K X) := by
  have hc : Commute (first Y) (first (Light.Wave.west J K X)) := by
    rw [commute_iff_eq,← first_mul,← first_mul,hy.eq]
  apply clip_commute hc (h.west X)
  rw [first_star,star_west]
  exact h.west (star X)

theorem Wired.east_clip (h : Wired v W L) (X : Matrix J J ℂ) :
    Commute (clip L (first Y)) (Light.Wave.east I K X) := by
  apply clip_commute (commute_second _ _) (h.east X)
  rw [second_star,star_east]
  exact h.east (star X)

theorem Wired.coefficient (h : Wired v W L) (hL : ‖L‖ ≤ 1)
    {δ : ℝ} (hδ : ‖L v - copy v hv v‖ ≤ δ) (X : Matrix I I ℂ) :
    let A := Light.Wave.west J K X
    ‖inner ℂ (A v) (clip L (first Y) v) - inner ℂ (A v) (Y v)‖ ≤
      (2*δ*‖Y‖)*‖A‖ := by
  let A := Light.Wave.west J K X
  have hv' : ‖L v‖ ≤ 1 := (L.le_opNorm v).trans (by rwa [hv,mul_one])
  have hc : ‖copy v hv v‖ ≤ 1 := by rw [LinearIsometry.norm_map,hv]
  have hn : 0 ≤ δ := (norm_nonneg _).trans hδ
  have est := inner_bound hv' hc hδ (first A) (first Y)
  rw [first_copy,first_copy,LinearIsometry.inner_map_map] at est
  dsimp only
  rw [clip_inner,h.west]
  exact est.trans (mul_le_mul (mul_le_mul_of_nonneg_left (first_le Y) (by positivity))
    (first_le A) (norm_nonneg _) (by positivity))

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
