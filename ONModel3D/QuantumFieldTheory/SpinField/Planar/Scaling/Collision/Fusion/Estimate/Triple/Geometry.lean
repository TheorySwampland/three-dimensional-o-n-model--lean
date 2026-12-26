module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition

/-! The ordinary endpoints and all auxiliary tips stay in the same
outer annulus. The cost of a single far leg is therefore uniform. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian
open NearLeg.Label (zone localSites)
open NearLeg.Mirror (tip)

variable {i j s : ℕ} {u v y z w : Site}

theorem remote_shift (hij : i + 2 ≤ j) (hw : w ∈ box (5*2^i/2)) (hu : dist u w ≤ (2:ℝ)^i) :
    Remote j u := by
  have hd : ‖w‖ ≤ 5 * (2:ℝ)^i / 2 := by
    refine (Critical.mem_box_norm.mp hw).trans (Nat.cast_div_le.trans ?_)
    push_cast
    exact le_rfl
  have hf : dist (far (2^j)) 0 = 4 * (2:ℝ)^j := by
    rw [dist_zero_right, far, Pi.norm_single, Int.norm_eq_abs]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hr := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij
  rw [pow_add] at hr
  have hz := dist_triangle u w 0
  rw [dist_zero_right w] at hz
  have h₁ := dist_triangle (far (2^j)) u 0
  have h₂ := dist_triangle (far (2^j)) 0 u
  rw [dist_comm 0 u] at h₂
  constructor <;> linarith only [hd, hf, hr, hz, hu, h₁, h₂, show 0 < (2:ℝ)^i by positivity]

theorem remote (hij : i + 2 ≤ j) (hw : w ∈ box (5*2^i/2)) : Remote j w :=
  remote_shift hij hw (by rw [dist_self]; positivity)

theorem in_box {δ : ℝ} {Y : Finset Site} (h : Apart (2^i) δ u v Y)
    (hy : y ∈ Y) (hz : z ∈ Y) (hw : w ∈ Y) :
    ∀ a ∈ [u,v,y,z,w], a ∈ box (5*2^i/2) := by
  have hm (a : Site) (ha : a ∈ Y) : a ∈ box (5*2^i/2) :=
    Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp (h.near ha)).trans
      (Nat.cast_le.mpr (by omega)))
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact h.left
  · exact h.right
  · exact hm _ hy
  · exact hm _ hz
  · exact hm _ hw

theorem remote_local (hij : i + 2 ≤ j) (hs : s ≤ 2^i)
    (hb : ∀ a ∈ [u,v,y,z,w], a ∈ box (5*2^i/2)) :
    ∀ a ∈ localSites {y,z,w,v} u s, Remote j a := by
  rintro a (rfl | ⟨q,hq,h⟩)
  · exact remote hij (hb _ List.mem_cons_self)
  have hq' : q ∈ [u,v,y,z,w] := by simp at hq ⊢; tauto
  exact remote_shift hij (hb q hq') (h.dist_le.trans (by exact_mod_cast hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
