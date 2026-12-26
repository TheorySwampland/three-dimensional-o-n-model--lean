module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor

/-! First fix the distance to the tip. The kernels from both endpoints
then have a common upper bound independent of the window size. Reducing
only the size and separation of the windows makes the kernel between
them dominate the fixed expense. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos factor_antitone window)
open Pole (tip tip_norm tip_apply axis axis_norm)
open scoped Topology

private theorem kernel_large {Δ : ℝ} (h : 0 < Δ) (C : ℝ) :
    ∃ δ > 0, ∀ x y : Point 2, x ≠ y → dist x y < δ → C < powerKernel Δ x y := by
  have hc : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have ht := Pole.tendsto_inv_origin h (tendsto_id (x := 𝓝 (0 : Point 2)))
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (ht.eventually_lt_const (inv_pos.mpr hc))
  refine ⟨δ,hδ,fun x y hxy hd => ?_⟩
  have hv : y-x ∈ Metric.ball (0 : Point 2) δ := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hd
  have hi : (powerKernel Δ 0 (y-x))⁻¹ < (max C 1)⁻¹ := he hv
  rw [show powerKernel Δ 0 (y-x) = powerKernel Δ x y by
    rw [powerKernel, powerKernel, zero_sub, neg_sub]] at hi
  exact (le_max_left _ _).trans_lt ((inv_lt_inv₀ (powerKernel_pos Δ hxy) hc).mp hi)

private theorem kernel_upper {Δ r : ℝ} {x y : Point 2} (h : 0 < Δ)
    (hr : 0 < r) (hd : r ≤ dist x y) : powerKernel Δ x y ≤ factor Δ r := by
  rw [dist_eq_norm] at hd
  exact factor_antitone h hr (hd.trans (norm_le_radius _))

private theorem windows {r u : ℝ} (hr : 0 < r) (hs : 32*r ≤ u) (hu : u ≤ 1/8) :
    ∃ W : Windows,
      (∀ x ∈ W.first.region ∪ W.second.region,
        1/2 ≤ dist 0 x ∧ u/2 ≤ dist tip x ∧ dist tip x ≤ 2*u) ∧
      ∀ x ∈ W.first.region, ∀ y ∈ W.second.region, dist x y ≤ 20*r := by
  let a := tip - u • tip
  let f := a + (8*r) • axis 2
  let g := a - (8*r) • axis 2
  have hp : 0 < u := by linarith only [hr,hs]
  have ha : dist tip a = u := by
    unfold a
    rw [dist_self_sub_right, norm_smul, Real.norm_eq_abs, abs_of_pos hp, tip_norm, mul_one]
  have hf : dist f a = 8*r := by
    unfold f
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), axis_norm, mul_one]
  have hg : dist g a = 8*r := by
    unfold g
    rw [dist_self_sub_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), axis_norm, mul_one]
  have hfg : dist f g = 16*r := by
    unfold f g
    rw [dist_eq_norm, add_sub_sub_cancel, ← add_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), axis_norm, mul_one]
    ring
  let U := (window f r).region ∪ (window g r).region
  have close (x : Point 2) (hx : x ∈ U) : dist x a ≤ 10*r := by
    rcases hx with hx | hx
    · change dist x f ≤ 2*r at hx
      linarith only [hx, hf, dist_triangle x f a]
    · change dist x g ≤ 2*r at hx
      linarith only [hx, hg, dist_triangle x g a]
  have bounds (x : Point 2) (hx : x ∈ U) : u/2 ≤ dist tip x ∧ dist tip x ≤ 2*u := by
    constructor
    · linarith only [hs, hr, ha, close x hx, dist_triangle tip x a]
    · linarith only [hs, hr, ha, close x hx, dist_triangle_right tip x a]
  have h₀ : dist 0 tip = 1 := by rw [dist_zero_left, tip_norm]
  have safe (x : Point 2) (hx : x ∈ U) : 4*r ≤ x 0 ∧ x 0 ≤ 1-4*r ∧ ‖x‖ ≤ 2 := by
    have hcoord := norm_le_pi_norm (x - a) 0
    rw [Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm, show a 0 = 1-u by
      simp [a, tip_apply]] at hcoord
    obtain ⟨hl,hh⟩ := abs_le.mp (hcoord.trans (close x hx))
    refine ⟨by linarith only [hl,hr,hs,hu], by linarith only [hh,hs,hr], ?_⟩
    rw [← dist_zero_left]
    linarith only [hu,h₀,(bounds x hx).2,dist_triangle 0 tip x]
  have apart (x : Point 2) (hx : x ∈ (window f r).region)
      (y : Point 2) (hy : y ∈ (window g r).region) : 4*r ≤ dist x y := by
    change dist x f ≤ 2*r at hx
    change dist y g ≤ 2*r at hy
    rw [dist_comm] at hx
    linarith only [hr,hfg,hx,hy,dist_triangle4 f x y g]
  refine ⟨⟨f,g,r,hr,by linarith only [hs,hu],safe,apart⟩,fun x hx => ⟨?_,bounds x hx⟩,?_⟩
  · linarith only [hu,h₀,(bounds x hx).2,dist_triangle_right 0 tip x]
  · intro x hx y hy
    linarith only [close x (.inl hx),close y (.inr hy),dist_triangle_right x y a]

theorem exists_strong {Δ b : ℝ} {d : ℕ} (h : 0 < Δ) (hb : 0 < b) (hd : 2 ≤ d) :
    ∃ (W : Windows) (B : ℝ), Strong W Δ b B d := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let C := factor Δ (1/2)
  obtain ⟨δ,hδ,ht⟩ := kernel_large h ((1 + (d : ℝ) * b * C) / b)
  let u := min (δ/4) (1/8)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1/8 := min_le_right _ _
  have hut : 2*u < δ := by linarith only [hδ, show u ≤ δ/4 from min_le_left _ _]
  let B := factor Δ (u/2)
  have hCB : C ≤ B := factor_antitone h (half_pos hu) (by linarith only [hu'])
  have hdb : 0 < 8 / (d : ℝ) * b := by positivity
  obtain ⟨η,hη,hp⟩ := kernel_large h
    ((3 + 2*b*expense d B + 8 * ((d : ℝ) * b * B)^2) / (8 / (d : ℝ) * b))
  let r := min (u/32) (η/32)
  have hr : 0 < r := by unfold r; positivity
  have hs : 32*r ≤ u := by linarith only [show r ≤ u/32 from min_le_left _ _]
  have hrt : 20*r < η := by linarith only [hη, show r ≤ η/32 from min_le_right _ _]
  obtain ⟨W,hw,he⟩ := windows hr hs hu'
  refine ⟨W,B,factor_pos Δ (half_pos hu),?_,?_⟩
  · intro x hx
    obtain ⟨h₀,hl,hu₁⟩ := hw x hx
    have hc : powerKernel Δ 0 x ≤ C := kernel_upper h (by norm_num) h₀
    refine ⟨hc.trans hCB, kernel_upper h (half_pos hu) hl, ?_⟩
    have hne := dist_pos.mp ((half_pos hu).trans_le hl)
    have hh := (div_lt_iff₀ hb).mp (ht tip x hne (hu₁.trans_lt hut))
    have hm := mul_le_mul_of_nonneg_left hc (mul_pos hd' hb).le
    linarith only [hh,hm]
  · intro x hx y hy
    have hne := dist_pos.mp (lt_of_lt_of_le (by have := W.pos; positivity) (W.apart x hx y hy))
    have hh := (div_lt_iff₀ hdb).mp (hp x y hne ((he x hx y hy).trans_lt hrt))
    rw [le_sub_iff_add_le]
    exact hh.le.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
