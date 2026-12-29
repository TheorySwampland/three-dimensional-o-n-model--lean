module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc.Frame
import Mathlib.Tactic.Linarith

/-! The old endpoint separation survives the common rotation. Reflecting
across the vertical axis converts it to clearance from the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {d r h u : ℝ} {z w : ℂ}

private def mirror (z : ℂ) : ℂ := ⟨-z.re,z.im⟩

private theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z :=
  Complex.ext (neg_neg z.re) rfl

private theorem mirror_orbit (d θ : ℝ) : mirror (orbit d θ) = orbit d (π-θ) := by
  apply Complex.ext
  · change -(orbit d θ).re = (orbit d (π-θ)).re
    simp only [orbit_re,cos_pi_sub,mul_neg]
  · change (orbit d θ).im = (orbit d (π-θ)).im
    simp only [orbit_im,sin_pi_sub]

private theorem mirror_dist (z w : ℂ) : dist (mirror z) (mirror w) = dist z w := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,mirror]
  ring

private theorem mirror_region {a b : ℝ} :
    z ∈ region d r a b ↔ mirror z ∈ region d r (π-b) (π-a) := by
  constructor
  · intro hz
    obtain ⟨θ, hθ, ht⟩ := ArcLoop.mem.mp hz
    refine ArcLoop.mem.mpr ⟨π-θ,⟨sub_le_sub_left hθ.2 _,sub_le_sub_left hθ.1 _⟩,?_⟩
    rwa [← mirror_orbit,mirror_dist]
  · intro hz
    obtain ⟨θ, hθ, ht⟩ := ArcLoop.mem.mp hz
    refine ArcLoop.mem.mpr ⟨π-θ,⟨by linarith only [hθ.2],by linarith only [hθ.1]⟩,?_⟩
    calc
      dist z (orbit d (π-θ)) = dist (mirror (mirror z)) (mirror (orbit d θ)) := by
        rw [mirror_mirror,mirror_orbit]
      _ = dist (mirror z) (orbit d θ) := mirror_dist ..
      _ < r := ht

private theorem mirror_last : z ∈ first d r h u ↔ mirror z ∈ last d r h u := by
  have ha : π-(π/2+u) = π/2-u := by ring
  have hb : π-(π/2-u-h) = π/2+u+h := by ring
  have hc : π-(π/2+u+h) = π/2-u-h := by ring
  have he : π-(π/2-u) = π/2+u := by ring
  have h₁ := mirror_region (d := d) (r := r) (z := z) (a := π/2-u-h) (b := π/2+u)
  have h₂ := mirror_region (d := d) (r := r) (z := z) (a := π/2-u) (b := π/2+u+h)
  rw [ha,hb] at h₁
  rw [hc,he] at h₂
  exact and_congr h₁ (not_congr h₂)

private theorem first_positive (hd : 0 < d) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hw : h+u ≤ 3*π/4) (hz : z ∈ first d r h u) : 0 < z.re := by
  by_contra! zx
  obtain ⟨θ,hθ,ht⟩ := ArcLoop.mem.mp hz.1
  have hθ' : θ < π/2-u := lt_of_not_ge fun hθ' => hz.2
    (ArcLoop.mem.mpr ⟨θ,⟨hθ',hθ.2.trans (le_add_of_nonneg_right hh)⟩,ht⟩)
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc
    ⟨by linarith only [hθ.1,hw,pi_pos],by linarith only [hθ',hu]⟩
  apply hz.2
  refine ArcLoop.mem.mpr ⟨π-θ,⟨by linarith only [hθ',hu],by linarith only [hθ.1]⟩,?_⟩
  refine lt_of_le_of_lt ((sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_) ht
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    orbit_re,orbit_im,cos_pi_sub,sin_pi_sub]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg zx (mul_nonneg hd.le hc)]

private theorem shifted_distance (hg : Gap d r) (hh : 0 < h) (hu : h ≤ 2*u)
    (hw : h+u ≤ 3*π/4) (hz : z ∈ first d r h u) (hw' : w ∈ last d r h u) :
    r/16*sin h ≤ dist z w := by
  let c := π/2-u-h
  let e := rotation (Circle.exp c)
  have h₁ (p : ℂ) : p ∈ region d r 0 (h+2*u) ↔ e p ∈ firstPatch d r h u := by
    simpa only [firstPatch,e,add_zero,show c+(h+2*u) = π/2+u by dsimp [c]; ring] using
      ArcLoop.rotated d r 0 (h+2*u) c p
  have h₂ (p : ℂ) : p ∈ region d r h (h+2*u+h) ↔ e p ∈ lastPatch d r h u := by
    simpa only [lastPatch,e,show c+h = π/2-u by dsimp [c]; ring,
      show c+(h+2*u+h) = π/2+u+h by dsimp [c]; ring] using
        ArcLoop.rotated d r h (h+2*u+h) c p
  have hz' : e.symm z ∈ (Loop.Lattice.ends d r h (2*u) h).left := by
    change e.symm z ∈ region d r 0 (h+2*u) \ region d r h (h+2*u+h)
    simpa only [first,Set.mem_sdiff,h₁,h₂,e.apply_symm_apply] using hz
  have hw'' : e.symm w ∈ (Loop.Lattice.ends d r h (2*u) h).right := by
    change e.symm w ∈ region d r h (h+2*u+h) \ region d r 0 (h+2*u)
    simpa only [last,Set.mem_sdiff,h₁,h₂,e.apply_symm_apply] using hw'
  rw [← e.symm.dist_map z w]
  exact Quiet.separated hg hh hu (by linarith only [hw]) hz' hw''

private theorem dist_mirror (z : ℂ) : dist z (mirror z) = 2*|z.re| := by
  have he : z - mirror z = ((2*z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,mirror] <;> ring
  rw [dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

theorem first_clearance (hg : Gap d r) (hh : 0 < h) (hu : h ≤ 2*u)
    (hw : h+u ≤ 3*π/4) (hz : z ∈ first d r h u) : r/32*sin h ≤ z.re := by
  have hpos := first_positive hg.large hh.le (by linarith only [hh,hu]) hw hz
  have hsep := shifted_distance hg hh hu hw hz (mirror_last.mp hz)
  rw [dist_mirror,abs_of_pos hpos] at hsep
  linarith only [hsep]

theorem last_clearance (hg : Gap d r) (hh : 0 < h) (hu : h ≤ 2*u)
    (hw : h+u ≤ 3*π/4) (hz : z ∈ last d r h u) : z.re ≤ -(r/32*sin h) := by
  have hz' : mirror z ∈ first d r h u := mirror_last.mpr (by rwa [mirror_mirror])
  have hp := first_clearance hg hh hu hw hz'
  change r/32*sin h ≤ -z.re at hp
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc
end
