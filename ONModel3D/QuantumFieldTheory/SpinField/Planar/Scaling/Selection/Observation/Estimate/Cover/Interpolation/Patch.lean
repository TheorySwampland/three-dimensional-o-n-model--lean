module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Blend
import Mathlib.Tactic.Linarith

/-! A local formula for the interpolant subtracts one common
polynomial before differentiating the weights. Only adjacent lattice
centers can enter this correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

variable {a : Spacing} {p : Point 2} {M : ℕ} {y z : Site}
    {Q : Site → Point 2 → ℝ}

def patch (M : ℕ) (y : Site) := (box M).filter fun z => y-z ∈ box 1

theorem patch_card (M : ℕ) (y : Site) : (patch M y).card ≤ (box 1).card :=
  card_le_card_of_injOn (fun z => y-z) (fun _ hz => (mem_filter.mp hz).2)
    (fun _ _ _ _ he => sub_right_injective he)

theorem patch_center (h : ‖p‖ ≤ a.val * M) :
    ∃ y ∈ box M, ‖p - point a y‖ < 3*a.val/4 := by
  by_contra! hf
  have he := sum_eq_zero (s := box M) (f := fun y => weight a y p)
    (fun y hy => weight_zero (hf y hy))
  exact one_ne_zero ((partition h).symm.trans he)

theorem neighbors (hy : ‖p - point a y‖ < 3*a.val/4) (hz : weight a z p ≠ 0) :
    y-z ∈ box 1 := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (point a y) p (point a z)
  rw [point_sub,norm_sub_rev (point a y)] at ht
  have hs : ‖y-z‖ < 2 := by
    apply lt_of_mul_lt_mul_left _ a.property.le
    linarith only [ht,hy,weight_radius hz,show 0 < a.val from a.property]
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  have hi := (norm_le_pi_norm (y-z) i).trans_lt hs
  rw [Int.norm_eq_abs] at hi
  have he : |(y-z) i| < (2:ℤ) := by exact_mod_cast hi
  rw [abs_lt] at he
  omega

theorem patch_radius (hy : ‖p - point a y‖ < 3*a.val/4) (hz : z ∈ patch M y) :
    ‖p - point a z‖ ≤ 4*a.val := by
  have hh := mem_box_norm.mp (mem_filter.mp hz).2
  rw [Nat.cast_one] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub p (point a y) (point a z)).trans ?_
  rw [point_sub]
  linarith only [hy,mul_le_mul_of_nonneg_left hh a.property.le,show 0 < a.val from a.property]

theorem patch_eq (Q : Site → Point 2 → ℝ) (hp : ‖p‖ ≤ a.val*M)
    (hy : ‖p - point a y‖ < 3*a.val/4) :
    blend a M Q p = Q y p + ∑ z ∈ patch M y, weight a z p * (Q z p - Q y p) := by
  have h : ∑ z ∈ patch M y, weight a z p * (Q z p - Q y p) =
      ∑ z ∈ box M, weight a z p * (Q z p - Q y p) :=
    sum_subset (filter_subset _ _) fun z hz hn => by
      have hw : weight a z p = 0 :=
        by_contra fun h => hn (mem_filter.mpr ⟨hz,neighbors hy h⟩)
      rw [hw,zero_mul]
  rw [h]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,partition hp,one_mul,blend]
  linarith only

theorem patch_local (Q : Site → Point 2 → ℝ) (hp : ‖p‖ < a.val*M)
    (hy : ‖p - point a y‖ < 3*a.val/4) :
    blend a M Q =ᶠ[𝓝 p]
      Q y + (fun q => ∑ z ∈ patch M y, weight a z q * (Q z q - Q y q)) := by
  have hc : Continuous (fun q : Point 2 => ‖q - point a y‖) := by fun_prop
  filter_upwards [(continuous_norm.tendsto p).eventually_lt_const hp,
    (hc.tendsto p).eventually_lt_const hy] with q h₁ h₂
  exact patch_eq Q h₁.le h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
