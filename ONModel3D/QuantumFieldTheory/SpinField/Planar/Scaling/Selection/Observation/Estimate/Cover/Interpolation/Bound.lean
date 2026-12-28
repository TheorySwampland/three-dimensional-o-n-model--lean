module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform derivative bound for the blended field of every
fixed order. The constant is independent of the number of grid
points and the spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

variable {a : Spacing} {M k d : ℕ} {Q : Site → Point 2 → ℝ}
    {p : Point 2} {y : Site} {B D : ℝ}

theorem interior (hM : 6 ≤ M) (ho : ∀ z ∉ box (M-6), Q z = 0)
    (hne : iteratedFDeriv ℝ k (blend a M Q) p ≠ 0) : ‖p‖ < a.val * M := by
  have he : blend a M Q = blend a (M-6) Q := by
    funext q
    symm
    rw [blend,blend]
    refine sum_subset (fun _ h => mem_box_norm.mpr ((mem_box_norm.mp h).trans
      (Nat.cast_le.mpr (Nat.sub_le ..)))) ?_
    intro z _ hz
    rw [ho z hz,Pi.zero_apply,mul_zero]
  rw [he] at hne
  have hp := blend_support a (M-6) Q (support_iteratedFDeriv_subset k hne)
  rw [Metric.mem_closedBall,dist_zero_right,Nat.cast_sub hM,Nat.cast_ofNat] at hp
  linarith only [hp,show 0 < a.val from a.property]

theorem correction (ha : a.val ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : ∀ (z : Site) (i : ℕ), i ≤ d →
      ‖iteratedFDeriv ℝ i (weight a z) p‖ ≤ B / a.val^i)
    (hQ : ∀ z, ContDiff ℝ ∞ (Q z))
    (he : ∀ z w q, w-z ∈ box 1 → ‖q-point a z‖ ≤ 4*a.val → ∀ i ≤ d,
      ‖iteratedFDeriv ℝ i (fun x => Q z x - Q w x) q‖ ≤ D*a.val^(d-i))
    (hy : ‖p-point a y‖ < 3*a.val/4) (M : ℕ) (hk : k ≤ d) :
    ‖iteratedFDeriv ℝ k (fun q => ∑ z ∈ patch M y, weight a z q * (Q z q - Q y q)) p‖ ≤
      (box 1).card * ((2:ℝ)^d * (B*D)) := by
  have hs (z : Site) : ContDiff ℝ ∞ (fun q => weight a z q * (Q z q - Q y q)) :=
    (smooth_weight a z).mul ((hQ z).sub (hQ y))
  rw [iteratedFDeriv_fun_sum_apply (f := fun z q => weight a z q * (Q z q - Q y q))
    (fun z _ => ((hs z).of_le (by simp)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  have hl (z : Site) (hz : z ∈ patch M y) :
      ‖iteratedFDeriv ℝ k (fun q => weight a z q * (Q z q - Q y q)) p‖ ≤ 2^d * (B*D) :=
    product_bound ha hB hD ((hQ z).sub (hQ y)) (hw z)
      (he z y p (mem_filter.mp hz).2 (patch_radius hy hz)) hk
  refine (sum_le_sum hl).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (patch_card M y)) (by positivity)

theorem bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Spacing} {M : ℕ} {Q : Site → Point 2 → ℝ} {D : ℝ},
      a.val ≤ 1 → 6 ≤ M → 0 ≤ D →
      (∀ z, ContDiff ℝ ∞ (Q z)) →
      (∀ z ∉ box (M-6), Q z = 0) →
      (∀ z p, ‖p-point a z‖ ≤ 4*a.val → ∀ k ≤ d,
        ‖iteratedFDeriv ℝ k (Q z) p‖ ≤ D) →
      (∀ z w p, w-z ∈ box 1 → ‖p-point a z‖ ≤ 4*a.val → ∀ k ≤ d,
        ‖iteratedFDeriv ℝ k (fun q => Q z q - Q w q) p‖ ≤ D*a.val^(d-k)) →
      ∀ k ≤ d, ∀ p, ‖iteratedFDeriv ℝ k (blend a M Q) p‖ ≤ C*D := by
  obtain ⟨B,hB,hw⟩ := weight_bound d
  refine ⟨1 + (box 1).card * ((2:ℝ)^d * B),by positivity,?_⟩
  intro a M Q D ha hM hD hQ ho hl he k hk p
  by_cases hne : iteratedFDeriv ℝ k (blend a M Q) p = 0
  · rw [hne,norm_zero]
    positivity
  have hp := interior hM ho hne
  obtain ⟨y,_,hy⟩ := patch_center hp.le
  have hs : ContDiff ℝ k (fun q => ∑ z ∈ patch M y, weight a z q * (Q z q - Q y q)) :=
    ContDiff.sum fun z _ =>
      ((smooth_weight a z).mul ((hQ z).sub (hQ y))).of_le (by simp)
  rw [((patch_local Q hp hy).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_add_apply ((hQ y).of_le (by simp)).contDiffAt hs.contDiffAt]
  have ht := correction ha hB.le hD (fun z i hi => hw a z i hi p) hQ he hy M hk
  have hr := hl y p (by linarith only [hy,show 0 < a.val from a.property]) k hk
  exact (norm_add_le ..).trans ((add_le_add hr ht).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
