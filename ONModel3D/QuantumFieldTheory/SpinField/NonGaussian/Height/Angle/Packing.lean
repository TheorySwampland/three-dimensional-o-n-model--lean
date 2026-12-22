module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Packing the centers in the common spherical shell from
`non-gaussianity/sectorstep/angle.md`. The centers can be images of
lattice points by an arbitrary fixed bi-Lipschitz map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {ι : Type*} {T : Finset ι} {z : ι → Space} {y x : Space} {ρ L r R : ℝ}

/-- Disjoint open balls with centers separated by at least twice their radius. -/
theorem packing_volume (hρ : 0 < ρ)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (z i) (z j)) :
    volume.real (⋃ i ∈ T, ball (z i) ρ) = T.card * ρ ^ 3 * unitVolume := by
  have hd : Set.PairwiseDisjoint (↑T) (fun i => ball (z i) ρ) := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun w hw hw' => ?_
    have h := hsep i hi j hj hij
    have h₁ : dist w (z i) < ρ := mem_ball.mp hw
    have h₂ : dist w (z j) < ρ := mem_ball.mp hw'
    linarith only [h, h₁, h₂, dist_comm w (z i), dist_triangle (z i) w (z j)]
  rw [measureReal_biUnion_finset hd (fun i _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)]
  simp only [volume_ball _ hρ, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Coarse packing bound for radii comparable to the diameter. -/
theorem packing_ball (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (z i) (z j))
    (hball : ∀ i ∈ T, dist (z i) x ≤ R) :
    (T.card : ℝ) * ρ ^ 3 ≤ (R + ρ) ^ 3 := by
  have hs : (⋃ i ∈ T, ball (z i) ρ) ⊆ ball x (R+ρ) := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := Set.mem_iUnion₂.mp hw
    refine mem_ball.mpr ((dist_triangle _ (z i) _).trans_lt ?_)
    exact (add_lt_add_of_lt_of_le (mem_ball.mp hiw) (hball i hi)).trans_eq (add_comm _ _)
  apply le_of_mul_le_mul_right _ unitVolume_pos
  rw [← packing_volume hρ hsep, ← volume_ball x (add_pos_of_nonneg_of_pos hR hρ)]
  exact measureReal_mono hs measure_ball_lt_top.ne

/-- The small balls lie in a radial shell of thickness 3r. Its cap area
costs only a constant times R², also when R is comparable to L. -/
theorem packing_shell (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrL : r < L) (hrR : 3*r ≤ R)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (z i) (z j))
    (hshell : ∀ i ∈ T, dist (z i) y ∈ Ico L (L+r))
    (hnear : ∀ i ∈ T, dist (z i) x ≤ R) :
    (T.card : ℝ) * ρ ^ 3 ≤ 864 * R ^ 2 * r := by
  have hr := hρ.trans_le hρr
  have hL := hr.trans hrL
  have hR : 0 < R := (by positivity : 0 < 3*r).trans_le hrR
  have hs : (⋃ i ∈ T, ball (z i) ρ) ⊆ sector y (L-r) (L+2*r) (cap L (x-y) (2*R)) := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := Set.mem_iUnion₂.mp hw
    exact tube_subset y x hr hrL hrR (hshell i hi) (hnear i hi) (ball_subset_ball hρr hiw)
  apply le_of_mul_le_mul_right _ unitVolume_pos
  rw [← packing_volume hρ hsep]
  refine (measureReal_mono hs (sector_finite (sub_pos.mpr hrL))).trans ?_
  refine (sector_upper y hr hrL (measurableSet_cap _ _ _)).trans ?_
  have ha := area_cap (x-y) hL (show 0 < 2*R by positivity)
  linarith only [mul_le_mul_of_nonneg_right ha hr.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle
end
