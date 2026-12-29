module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sites of the layer near a planar set, and their translates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift

open Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Stress.Fixed.Construction.Displacement (Centered.translated_cmi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B J W : Finset Site}
    {x y u : Site} {ω : Circle × ℂ} {s t t' d r w R : ℝ} {M M' : ℕ}

/-- The sites of the layer in a large cube. -/
def plane (M : ℕ) : Finset Site := (box M).filter fun x => x 0 = 0

/-- The sites of the layer at distance at most t from A. -/
def near (A : Finset Site) (t : ℝ) (M : ℕ) : Finset Site :=
  (plane M).filter fun x => ∃ y ∈ A, ‖x - y‖ ≤ t

theorem mem_plane : x ∈ plane M ↔ ‖x‖ ≤ M ∧ x 0 = 0 := by
  rw [plane,mem_filter,mem_box]

theorem plane_flat (M : ℕ) : Flat (plane M) := fun _ hx => (mem_plane.mp hx).2

theorem near_flat : Flat (near A t M) := fun _ hx => plane_flat M _ (mem_filter.mp hx).1

theorem mem_near (hA : ∀ y ∈ A, ‖y‖ ≤ R) (h : R + t ≤ M) :
    x ∈ near A t M ↔ x 0 = 0 ∧ ∃ y ∈ A, ‖x - y‖ ≤ t := by
  rw [near,mem_filter,mem_plane]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun hx => ⟨⟨?_,hx.1⟩,hx.2⟩⟩
  obtain ⟨_,y,hy,hd⟩ := hx
  have h₁ := norm_add_le (x - y) y
  rw [sub_add_cancel] at h₁
  linarith only [h₁,hd,hA y hy,h]

theorem mem_shift : x ∈ move u A ↔ x - u ∈ A := by
  have h := mem_move (Λ := A) u (x - u)
  rwa [add_sub_cancel] at h

theorem near_shift (hA : ∀ y ∈ A, ‖y‖ ≤ R) (h : R + t ≤ M) (h' : R + t' ≤ M')
    (hu : u 0 = 0) (hd : ‖u‖ ≤ d) (ht : t' + d ≤ t) (hx : x ∈ near A t' M') :
    x - u ∈ near A t M := by
  obtain ⟨h₀,y,hy,hn⟩ := (mem_near hA h').mp hx
  refine (mem_near hA h).mpr ⟨by rw [Pi.sub_apply,h₀,hu,sub_zero],y,hy,?_⟩
  rw [sub_right_comm]
  linarith only [norm_sub_le (x - y) u,hn,hd,ht]

/-- After a translation the record outside a smaller neighborhood is
given to the far side. -/
theorem translated (hν : IsFreeBoundaryState betaChi ν) (hA : ∀ y ∈ A, ‖y‖ ≤ R)
    (hf : Flat A) (h : R + t ≤ M) (h' : R + t' ≤ M') (hM : M + d ≤ M') (hu : u 0 = 0)
    (hd : ‖u‖ ≤ d) (hd' : d ≤ t') (ht : t' + d ≤ t) :
    Layer.cmi ν (near A t M \ W) A (plane M \ near A t M) ≤
      Layer.cmi ν (near A t' M' \ move u W) (move u A) (plane M' \ near A t' M') := by
  rw [← Centered.translated_cmi hν u]
  have hp {x : Site} (hx : x - u ∈ plane M) : x ∈ plane M' := by
    obtain ⟨h₁,h₂⟩ := mem_plane.mp hx
    rw [Pi.sub_apply,hu,sub_zero] at h₂
    refine mem_plane.mpr ⟨?_,h₂⟩
    have h₃ := norm_add_le (x - u) u
    rw [sub_add_cancel] at h₃
    linarith only [h₁,h₃,hd,hM]
  have he : move u (near A t M \ W) ∩ near A t' M' = near A t' M' \ move u W := by
    ext x
    rw [mem_inter,mem_shift,mem_sdiff,mem_sdiff,mem_shift]
    exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,
      fun hx => ⟨⟨near_shift hA h h' hu hd ht hx.1,hx.2⟩,hx.1⟩⟩
  rw [← he]
  refine release hν (fun x hx => ?_) (fun x hx => ?_) (disjoint_left.mpr fun x hx hy => ?_)
  · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (mem_shift.mp hx)
    exact mem_sdiff.mpr ⟨hp h₁,fun hn => h₂ (near_shift hA h h' hu hd ht hn)⟩
  · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hp (mem_filter.mp (mem_sdiff.mp (mem_shift.mp h₁)).1).1,h₂⟩
  refine (mem_sdiff.mp hy).2 ((mem_near hA h').mpr ⟨?_,x - u,mem_shift.mp hx,?_⟩)
  · have h₁ := hf _ (mem_shift.mp hx)
    rwa [Pi.sub_apply,hu,sub_zero] at h₁
  rw [sub_sub_cancel]
  exact hd.trans hd'

/-- Two shifted columns are separated in the frame. -/
theorem apart {v : Site} {a b : ℝ}
    (hu : ‖spot ω (x + u) - spot ω x - (a:ℂ)‖ ≤ 1)
    (hv : ‖spot ω (y + v) - spot ω y - (b:ℂ)‖ ≤ 1)
    (hx : spot ω x ∈ Column w r) (hy : spot ω y ∈ Column w r) :
    |a - b| - 2 - 2*(w*r) ≤ 2 * ‖x + u - (y + v)‖ := by
  have h₁ := (Complex.abs_re_le_norm _).trans hu
  have h₂ := (Complex.abs_re_le_norm _).trans hv
  have h₃ := (Complex.abs_re_le_norm _).trans (spot_le ω (x + u) (y + v))
  simp only [Complex.sub_re,Complex.ofReal_re] at h₁ h₂ h₃
  have h₄ := hx.1
  have h₅ := hy.1
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅
  have h₆ : |a - b| ≤ 2 * ‖x + u - (y + v)‖ + 2 + 2*(w*r) :=
    abs_le.mpr ⟨by linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2],
      by linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]⟩
  linarith only [h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift
end
