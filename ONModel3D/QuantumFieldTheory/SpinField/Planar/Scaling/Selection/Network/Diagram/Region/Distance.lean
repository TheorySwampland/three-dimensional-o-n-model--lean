module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The distances from a fixed point to a closed shell range over one
closed interval. The connected sphere fills all values between the two
axial extrema, including when the intersection is off the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram

open Metric Set QFTInfra.Foundation

private theorem two_distances (c z : Volume.Space) {r t : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Icc |dist c z - r| (dist c z + r)) :
    ∃ y : Volume.Space, dist y c = r ∧ dist y z = t := by
  by_cases h : c = z
  · subst z
    obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := c)).mpr hr
    obtain rfl : t = r := by simpa [abs_of_nonneg hr] using ht
    exact ⟨y, mem_sphere.mp hy, mem_sphere.mp hy⟩
  let d := dist c z
  have hd : 0 < d := dist_pos.mpr h
  let u : Volume.Space := d⁻¹ • (z-c)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le),
      ← dist_eq_norm, dist_comm z c, inv_mul_cancel₀ hd.ne']
  let f (x : ℝ) : Volume.Space := c + x • u
  have hfc : f 0 = c := by simp [f]
  have hfz : f d = z := by simp [f, u, smul_smul, mul_inv_cancel₀ hd.ne']
  have hf (x y : ℝ) : dist (f x) (f y) = |x-y| := by
    change dist (c+x • u) (c+y • u) = |x-y|
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hm (x : ℝ) (hx : |x| = r) : f x ∈ sphere c r := by
    rw [mem_sphere, ← hfc, hf, sub_zero, hx]
  have h₁ : dist (f r) z = |d-r| := by rw [← hfz, hf, abs_sub_comm]
  have h₂ : dist (f (-r)) z = d + r := by
    rw [← hfz, hf, show -r-d = -(r+d) by linarith, abs_neg,
      abs_of_nonneg (add_nonneg hr hd.le), add_comm]
  have hdim : 1 < Module.rank ℝ Volume.Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  obtain ⟨y, hy, he⟩ := (isPreconnected_sphere hdim c r).intermediate_value
    (hm r (abs_of_nonneg hr)) (hm (-r) (by simp [abs_of_nonneg hr]))
    (continuous_id.dist continuous_const).continuousOn
    (show t ∈ Icc (dist (f r) z) (dist (f (-r)) z) by rwa [h₁, h₂])
  exact ⟨y, mem_sphere.mp hy, he⟩

/-- Minimum distance from a point at distance `d` from the shell center. -/
def shellNear (d lo hi : ℝ) : ℝ := max 0 (max (d-hi) (lo-d))

theorem shell_distance_iff (c z : Volume.Space) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hlu : lo ≤ hi) (t : ℝ) :
    (∃ y : Volume.Space, lo ≤ dist y c ∧ dist y c ≤ hi ∧ dist y z = t) ↔
      t ∈ Icc (shellNear (dist c z) lo hi) (dist c z + hi) := by
  let d := dist c z
  have hd : 0 ≤ d := dist_nonneg
  constructor
  · rintro ⟨y, hlow, hhigh, rfl⟩
    have h₁ := dist_triangle c y z
    have h₂ := dist_triangle y z c
    have h₃ := dist_triangle y c z
    rw [dist_comm c y] at h₁
    rw [dist_comm z c] at h₂
    exact ⟨max_le (dist_nonneg) (max_le (by linarith) (by linarith)), by linarith⟩
  · rintro ⟨htmin, htmax⟩
    have ht : 0 ≤ t := (le_max_left _ _).trans htmin
    have h₁ : d-hi ≤ t := ((le_max_left _ _).trans (le_max_right 0 _)).trans htmin
    have h₂ : lo-d ≤ t := ((le_max_right _ _).trans (le_max_right 0 _)).trans htmin
    let r := max lo |d-t|
    have hrl : lo ≤ r := le_max_left _ _
    have hr : 0 ≤ r := hlo.trans hrl
    have hru : r ≤ hi := max_le hlu (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hrd : r ≤ d+t := max_le (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hr' := abs_le.mp (le_max_right lo |d-t|)
    have habs : |d-r| ≤ t := abs_le.mpr ⟨by linarith, by linarith [hr'.2]⟩
    obtain ⟨y, hc, hz⟩ := two_distances c z hr ⟨habs, by linarith [hr'.1]⟩
    exact ⟨y, by rwa [hc], by rwa [hc], hz⟩

theorem radius_shell_distance_iff (c z : Point 2) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hlu : lo ≤ hi) (t : ℝ) :
    (∃ y : Point 2, lo ≤ radius (y-c) ∧ radius (y-c) ≤ hi ∧ radius (y-z) = t) ↔
      t ∈ Icc (shellNear (radius (c-z)) lo hi) (radius (c-z) + hi) := by
  rw [← Volume.dist_center c z, ← shell_distance_iff (Volume.center c) (Volume.center z) hlo hlu]
  constructor
  · rintro ⟨y, h₁, h₂, h₃⟩
    exact ⟨Volume.center y, by simpa only [Volume.dist_center] using h₁,
      by simpa only [Volume.dist_center] using h₂, by simpa only [Volume.dist_center] using h₃⟩
  · rintro ⟨y, h₁, h₂, h₃⟩
    obtain ⟨x, rfl⟩ : ∃ x, Volume.center x = y := ⟨WithLp.ofLp y, WithLp.toLp_ofLp _ _⟩
    exact ⟨x, by simpa only [Volume.dist_center] using h₁,
      by simpa only [Volume.dist_center] using h₂, by simpa only [Volume.dist_center] using h₃⟩

theorem radius_triangle (x y z : Point 2) :
    radius (x-z) ≤ radius (x-y) + radius (y-z) := by
  simpa only [Volume.dist_center] using dist_triangle (Volume.center x) (Volume.center y)
    (Volume.center z)

theorem radius_distance_comm (x y : Point 2) : radius (x-y) = radius (y-x) := by
  simp only [← Volume.dist_center, dist_comm (Volume.center x) (Volume.center y)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram
end
