module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Glue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower bound for slabs on disjoint time intervals gives one for all
shifts, also with overlap. The short shifts retain a fixed part of the
square of the norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : ℕ} {E : ℝ}
    {U : ℤ → H →ₗᵢ[ℝ] H} {h : ℕ → H}

namespace Glued

variable (g : Glued U h s E) (hp : Separated U h s E)

include g hp

/-- A shift by at most the length: three of the four pairings are on
disjoint intervals, the fourth one is a square. -/
theorem overlap {n : ℕ} (hn : n ≤ s) :
    ‖upper U h s (s-n)‖^2 - 3685 * unit h s E ≤ ⟪h s,U n (h s)⟫_ℝ := by
  have hE := g.error_nonneg
  let F := upper U h s
  have h₁ := g.split_near (show n+(s-n) = s by omega)
  have h₂ := g.split_near (show (s-n)+n = s by omega)
  have h₂' : ‖U n (h s) - U n (F (s-n) + U ((s-n : ℕ):ℤ) (F n))‖ ≤ 5*E := by
    rw [← map_sub,(U n).norm_map]
    exact h₂
  have h₃ : ‖F n + U n (F (s-n))‖ ≤ ‖U n (h s)‖ + 5*E := by
    rw [(U n).norm_map]
    have h' := norm_sub_le (h s) (h s - (F n + U n (F (s-n))))
    rw [sub_sub_cancel] at h'
    linarith only [h',h₁]
  have key := Glued.close h₁ h₂' h₃
  rw [(U n).norm_map] at key
  have c₁ := g.pair hp (show n ≤ 4*s by omega) (show s-n ≤ 4*s by omega) 0
  have c₂ := g.pair hp (show n ≤ 4*s by omega) (show n ≤ 4*s by omega) (s-n)
  have c₃ := g.pair hp (show s-n ≤ 4*s by omega) (show n ≤ 4*s by omega) 0
  have hs : ((n:ℤ) + ((s-n : ℕ):ℤ)) = s := by omega
  rw [Nat.cast_zero,add_zero] at c₁ c₃
  have e : ⟪F n + U n (F (s-n)),U n (F (s-n) + U ((s-n : ℕ):ℤ) (F n))⟫_ℝ = ⟪F n,U n (F (s-n))⟫_ℝ +
      ⟪F n,U ((n:ℤ)+((s-n : ℕ):ℤ)) (F n)⟫_ℝ + ‖F (s-n)‖^2 + ⟪F (s-n),U ((s-n : ℕ):ℤ) (F n)⟫_ℝ := by
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,Glued.move,Glued.move,real_inner_self_eq_norm_sq,g.add]
    ring
  rw [e] at key
  have hu : 5*E*(2*‖h s‖+5*E) ≤ 25 * unit h s E := by
    unfold unit
    nlinarith only [mul_nonneg hE (norm_nonneg (h s)),mul_nonneg hE hE]
  change ‖F (s-n)‖^2 - _ ≤ _
  linarith only [key,c₁,c₂,c₃,hu]

/-- Short shifts keep an eighth of the square. -/
theorem short {n : ℕ} (hn : 2*n ≤ s) : ‖h s‖^2/8 - 5120 * unit h s E ≤ ⟪h s,U n (h s)⟫_ℝ := by
  have hE := g.error_nonneg
  let F := upper U h s
  have hD := g.upper_bound hp (show s-n ≤ 4*s by omega)
  have h₁ := g.overlap hp (show n ≤ s by omega)
  have h₂ := g.upper_add (a := n) (b := s-2*n) (by omega)
  rw [show n+(s-2*n) = s-n by omega] at h₂
  have h₃ := g.pair hp (show n ≤ 4*s by omega) (show s-2*n ≤ 4*s by omega) 0
  rw [Nat.cast_zero,add_zero] at h₃
  have h₄ : ‖F n + U n (F (s-2*n))‖ ≤ ‖F (s-n)‖ + 4*E := by
    have h' := norm_sub_le (F (s-n)) (F (s-n) - F n - U n (F (s-2*n)))
    rw [show F (s-n) - (F (s-n) - F n - U n (F (s-2*n))) = F n + U n (F (s-2*n)) by abel] at h'
    linarith only [h',h₂]
  have h₅ := norm_add_sq_real (F n) (U n (F (s-2*n)))
  have h₆ := pow_le_pow_left₀ (norm_nonneg _) h₄ 2
  have h₇ : ‖h s‖ ≤ ‖F n‖ + ‖F (s-n)‖ + 5*E := by
    have h' := g.split_near (show n+(s-n) = s by omega)
    have h'' := norm_add₃_le (a := h s - (F n + U n (F (s-n)))) (b := F n) (c := U n (F (s-n)))
    rw [show h s - (F n + U n (F (s-n))) + F n + U n (F (s-n)) = h s by abel,(U n).norm_map] at h''
    linarith only [h',h'']
  have h₈ := pow_le_pow_left₀ (norm_nonneg _) h₇ 2
  have h₉ := mul_le_mul_of_nonneg_left hD (show 0 ≤ 8*E by linarith only [hE])
  change ‖F (s-n)‖^2 - _ ≤ _ at h₁
  change 8*E*‖F (s-n)‖ ≤ _ at h₉
  change _ ≤ ⟪F n,U n (F (s-2*n))⟫_ℝ at h₃
  have hu : unit h s E = E*‖h s‖ + E*E := by unfold unit; ring
  rw [hu] at h₁ h₃ ⊢
  nlinarith only [h₁,h₃,h₅,h₆,h₈,h₉,sq_nonneg (‖F n‖ - ‖F (s-n)‖),sq_nonneg (‖F n‖ + ‖F (s-n)‖ - 5*E),
    sq_nonneg ‖U n (F (s-2*n))‖,mul_nonneg hE (norm_nonneg (h s)),mul_nonneg hE hE]

theorem all (n : ℕ) : -(5120 * unit h s E) ≤ ⟪h s,U n (h s)⟫_ℝ := by
  have hu := g.unit_nonneg
  rcases le_or_gt n s with hn | hn
  · have h₁ := g.overlap hp hn
    nlinarith only [h₁,hu,sq_nonneg ‖upper U h s (s-n)‖]
  · have hE := g.error_nonneg
    have h₁ := g.upper_near le_rfl (show s ≤ 7*s by omega)
    rw [norm_sub_rev] at h₁
    have h₂ : ‖U n (h s) - U n (upper U h s s)‖ ≤ E := by rwa [← map_sub,(U n).norm_map]
    have h₃ : ‖upper U h s s‖ ≤ ‖U n (h s)‖ + E := by
      rw [(U n).norm_map]
      have h' := norm_sub_le (h s) (h s - upper U h s s)
      rw [sub_sub_cancel] at h'
      linarith only [h',h₁]
    have key := Glued.close h₁ h₂ h₃
    rw [(U n).norm_map] at key
    have h₄ := g.pair hp (show s ≤ 4*s by omega) (show s ≤ 4*s by omega) (n-s)
    rw [show ((s:ℤ) + ((n-s : ℕ):ℤ)) = n by omega] at h₄
    have hu' : unit h s E = E*‖h s‖ + E*E := by unfold unit; ring
    rw [hu'] at h₄ hu ⊢
    nlinarith only [key,h₄,hu,mul_nonneg hE (norm_nonneg (h s)),mul_nonneg hE hE]

end Glued

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
