module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering three inverse powers from fixed radii

After multiplication by the cube of the radius the expansion becomes
a polynomial of degree at most two. Three evaluations determine its
coefficients before any limit in the angular variable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

variable {ι : Type*} {l : Filter ι}
    {a b c : ι → ℝ} {f : ℝ → ℝ} {R : ℝ}

def Poly (a b c t : ℝ) : ℝ := a * t^2 + b * t + c

theorem coefficient (hr : 0 < R)
    (h : ∀ t : ℝ, 0 < t → t < R →
      Tendsto (fun k => Poly (a k) (b k) (c k) t) l (𝓝 (f t))) :
    (∃ x, Tendsto a l (𝓝 x)) ∧ (∃ y, Tendsto b l (𝓝 y)) ∧ (∃ z, Tendsto c l (𝓝 z)) := by
  let t := R/4
  have ht : 0 < t := by unfold t; positivity
  have h₁ := h t ht (by unfold t; linarith)
  have h₂ := h (2*t) (by positivity) (by unfold t; linarith)
  have h₃ := h (3*t) (by positivity) (by unfold t; linarith)
  have ha := (((h₃.sub (h₂.const_mul 2)).add h₁).div_const (2*t^2))
  have hea : (fun k =>
      (Poly (a k) (b k) (c k) (3*t) - 2*Poly (a k) (b k) (c k) (2*t) +
        Poly (a k) (b k) (c k) t)/(2*t^2)) = a := by
    funext i
    unfold Poly
    field_simp
    ring
  rw [hea] at ha
  have hb := ((h₂.sub h₁).div_const t).sub (ha.const_mul (3*t))
  have heb : (fun k =>
      (Poly (a k) (b k) (c k) (2*t) - Poly (a k) (b k) (c k) t)/t - 3*t*a k) = b := by
    funext i
    unfold Poly
    field_simp
    ring
  rw [heb] at hb
  have hc := (h₁.sub (ha.mul_const (t^2))).sub (hb.mul_const t)
  have hec : (fun k => Poly (a k) (b k) (c k) t - a k*t^2 - b k*t) = c := by
    funext i
    unfold Poly
    ring
  rw [hec] at hc
  exact ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hc⟩⟩

theorem poly_limit [l.NeBot] (hr : 0 < R)
    (h : ∀ t : ℝ, 0 < t → t < R →
      Tendsto (fun k => Poly (a k) (b k) (c k) t) l (𝓝 (f t))) :
    ∃ x y z, Tendsto a l (𝓝 x) ∧ Tendsto b l (𝓝 y) ∧ Tendsto c l (𝓝 z) ∧
      ∀ t : ℝ, 0 < t → t < R → f t = Poly x y z t := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := coefficient hr h
  exact ⟨x,y,z,hx,hy,hz,fun t ht hu => tendsto_nhds_unique (h t ht hu)
    (((hx.mul_const (t^2)).add (hy.mul_const t)).add hz)⟩

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
