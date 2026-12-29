module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
import Mathlib.Tactic.Linarith

/-! Flipping a rectangular reading flips its physical window and lattice support together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip

open Filter Set UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (InRect rectangle mem_rectangle samplePoint)
open scoped ComplexConjugate

def plane (f : Flip) (z : ℂ) : ℂ :=
  match f with
  | .swap => ⟨z.im, z.re⟩
  | .reflect => conj z

theorem plane_twice (f : Flip) (z : ℂ) : f.plane (f.plane z) = z := by
  cases f
  · rfl
  · simp [plane]

private theorem mem_plane_image (f : Flip) {D : Set ℂ} {z : ℂ} :
    z ∈ f.plane '' D ↔ f.plane z ∈ D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [f.plane_twice]
  · intro hz
    exact ⟨f.plane z, hz, f.plane_twice z⟩

theorem swap_rectangle (a b : ℂ) :
    Flip.swap.plane '' rectangle a b = rectangle (Flip.swap.plane a) (Flip.swap.plane b) := by
  ext z
  rw [mem_plane_image, mem_rectangle, mem_rectangle]
  change (a.re ≤ z.im ∧ a.im ≤ z.re) ∧ (z.im ≤ b.re ∧ z.re ≤ b.im) ↔
    (a.im ≤ z.re ∧ a.re ≤ z.im) ∧ (z.re ≤ b.im ∧ z.im ≤ b.re)
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> exact ⟨⟨h₂, h₁⟩, h₄, h₃⟩

theorem reflect_rectangle (a b : ℂ) :
    Flip.reflect.plane '' rectangle a b = rectangle ⟨a.re, -b.im⟩ ⟨b.re, -a.im⟩ := by
  ext z
  rw [mem_plane_image, mem_rectangle, mem_rectangle]
  change (a.re ≤ z.re ∧ a.im ≤ -z.im) ∧ (z.re ≤ b.re ∧ -z.im ≤ b.im) ↔
    (a.re ≤ z.re ∧ -b.im ≤ z.im) ∧ (z.re ≤ b.re ∧ z.im ≤ -a.im)
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨h₁, by linarith only [h₄]⟩, h₃, by linarith only [h₂]⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨h₁, by linarith only [h₄]⟩, h₃, by linarith only [h₂]⟩

theorem plane_samplePoint (f : Flip) (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) :
    f.plane (samplePoint t i x) = samplePoint t i (f.site x) := by
  have hre (y : Sweep.Site) : (samplePoint t i y).re = Real.exp (-(t i)) * (y 0 : ℝ) := by
    rw [samplePoint, Complex.smul_re, Sweep.embed_re, smul_eq_mul]
  have him (y : Sweep.Site) : (samplePoint t i y).im = Real.exp (-(t i)) * (y 1 : ℝ) := by
    rw [samplePoint, Complex.smul_im, Sweep.embed_im, smul_eq_mul]
  cases f <;> apply Complex.ext <;> simp [plane, site, hre, him]

theorem inRect (f : Flip) {V : Ultrafilter Index} {t : ℕ → ℝ} {D : Set ℂ} {P : Patch}
    (hP : InRect V t D P) :
    InRect V t (f.plane '' D) (fun i n => (P i n).map f.site.toEmbedding) := by
  obtain ⟨a, b, hsub, hP⟩ := hP
  have hrect : ∃ c d : ℂ, f.plane '' rectangle a b = rectangle c d := by
    cases f
    · exact ⟨_, _, swap_rectangle a b⟩
    · exact ⟨_, _, reflect_rectangle a b⟩
  obtain ⟨c, d, he⟩ := hrect
  refine ⟨c, d, he ▸ Set.image_mono hsub, hP.mono ?_⟩
  intro p hp y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change samplePoint t p.1 (f.site x) ∈ rectangle c d
  rw [← he, ← f.plane_samplePoint]
  exact ⟨_, hp x hx, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip
end
