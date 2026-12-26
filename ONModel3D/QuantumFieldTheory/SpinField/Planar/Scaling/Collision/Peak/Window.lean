module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! First fix the distance to the tip. The kernels from both endpoints
then have a common upper bound independent of the window size. Reducing
only the size and separation of the windows makes the kernel between
them dominate the fixed expense. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Filter QFTInfra.Foundation
open Collision.Ring (factor_antitone window)
open Pole (tip tip_norm tip_apply axis axis_norm)
open scoped Topology

private theorem kernel_large {Γ : Ring.Gauge}
    (h : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.radial t ≤ Γ.radial r)
    (hsing : Tendsto Γ.radial (𝓝[>] 0) atTop) (C : ℝ) :
    ∃ δ > 0, ∀ x y : Point 2, x ≠ y → dist x y < δ → C < Γ.kernel x y := by
  obtain ⟨t,ht,hC⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hsing.eventually (eventually_gt_atTop C))).exists
  refine ⟨t/2,half_pos ht,fun x y hxy hd => hC.trans_le ?_⟩
  apply h (radius_pos (sub_ne_zero.mpr hxy))
  rw [dist_eq_norm] at hd
  exact (Ring.radius_le_two_norm _).trans (by linarith only [hd])

private theorem kernel_upper {Γ : Ring.Gauge} {r : ℝ} {x y : Point 2}
    (h : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.radial t ≤ Γ.radial r)
    (hr : 0 < r) (hd : r ≤ dist x y) : Γ.kernel x y ≤ Γ.radial r := by
  rw [dist_eq_norm] at hd
  exact h hr (hd.trans (norm_le_radius _))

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

private theorem strong_of_radial {Γ : Ring.Gauge} {b : ℝ} {d : ℕ}
    (h : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.radial t ≤ Γ.radial r)
    (hsing : Tendsto Γ.radial (𝓝[>] 0) atTop) (hb : 0 < b) (hd : 2 ≤ d) :
    ∃ (W : Windows) (B : ℝ), StrongAt W Γ b B d := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let C := Γ.radial (1/2)
  obtain ⟨δ,hδ,ht⟩ := kernel_large h hsing ((1 + (d : ℝ) * b * C) / b)
  let u := min (δ/4) (1/8)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1/8 := min_le_right _ _
  have hut : 2*u < δ := by linarith only [hδ, show u ≤ δ/4 from min_le_left _ _]
  let B := Γ.radial (u/2)
  have hCB : C ≤ B := h (half_pos hu) (by linarith only [hu'])
  have hdb : 0 < 8 / (d : ℝ) * b := by positivity
  obtain ⟨η,hη,hp⟩ := kernel_large h hsing
    ((3 + 2*b*expense d B + 8 * ((d : ℝ) * b * B)^2) / (8 / (d : ℝ) * b))
  let r := min (u/32) (η/32)
  have hr : 0 < r := by unfold r; positivity
  have hs : 32*r ≤ u := by linarith only [show r ≤ u/32 from min_le_left _ _]
  have hrt : 20*r < η := by linarith only [hη, show r ≤ η/32 from min_le_right _ _]
  obtain ⟨W,hw,he⟩ := windows hr hs hu'
  refine ⟨W,B,Γ.positive (half_pos hu),?_,?_⟩
  · intro x hx
    obtain ⟨h₀,hl,hu₁⟩ := hw x hx
    have hc : Γ.kernel 0 x ≤ C := kernel_upper h (by norm_num) h₀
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

theorem exists_strong_at {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {b : ℝ} {d : ℕ}
    (h : Ring.Control ν z Γ) (hb : 0 < b) (hd : 2 ≤ d) :
    ∃ (W : Windows) (B : ℝ), StrongAt W Γ b B d :=
  strong_of_radial h.decrease h.singular hb hd

theorem exists_strong {Δ b : ℝ} {d : ℕ} (h : 0 < Δ) (hb : 0 < b) (hd : 2 ≤ d) :
    ∃ (W : Windows) (B : ℝ), Strong W Δ b B d := by
  obtain ⟨W,B,hs⟩ := strong_of_radial (Γ := Ring.homogeneous Δ) (fun {_ _} => factor_antitone h)
    (tendsto_rpow_neg_nhdsGT_zero (by linarith only [h] : -2 * Δ < 0)) hb hd
  exact ⟨W,B,hs.original⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
