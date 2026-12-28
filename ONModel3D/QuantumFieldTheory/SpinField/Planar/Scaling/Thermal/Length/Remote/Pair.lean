module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Inner

/-! On a window which has just been reached, the physical
two-point lower bound persists even after deleting the exterior
clocks and identifying an arbitrary set of vertices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Critical.Drop (axial)
open Arrival (place cube)
open NonGaussian.Bridge (response freeGraph)
open Weak (level)

variable {I : Type} [Fintype I] {β : Band} {c : ℝ} {N L t : ℕ}
    {w z x y : Site} {π : ↥(box N) → I} {q : I → ℝ}

omit [Fintype I] in
theorem coordinates (hL : 3 ≤ L) (hq : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hx : x-z ∈ box (3*t)) :
    (place N w x).val = w+x ∧ cube (w+z) (3*t) (place N w x) ∧ q (π (place N w x)) = 1 := by
  have h₁ : x-z ∈ box (L*t) := Cut.box_subset (Nat.mul_le_mul_right _ hL) hx
  have h₂ := hq.room _ h₁
  rw [show w+z+(x-z) = w+x by abel] at h₂
  have he : (place N w x).val = w+x := by rw [place,dite_eq_left h₂]
  refine ⟨he,?_,hq.intact _ ?_⟩
  · rwa [cube,he,add_sub_add_left_eq_sub]
  · rw [cube,he,add_sub_add_left_eq_sub]
    exact h₁

theorem Inner.pair (h : Inner β c t) (hL : 6 ≤ L)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hq : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hx : x-z ∈ box (3*t)) (hy : y-z ∈ box (3*t)) :
    c/2 * level β t ^ 2 ≤
      response (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
        (π (place N w x)) (π (place N w y)) := by
  obtain ⟨h₁,h₂,_⟩ := coordinates (by omega) hq hx
  obtain ⟨h₃,h₄,_⟩ := coordinates (by omega) hq hy
  have hu := Interior.residual (in_band β.property) hq _ _ h₂ h₄ (Nat.mul_le_mul_right t hL)
  rw [h₁,h₃,add_sub_add_left_eq_sub] at hu
  have hd : y-x ∈ box (6*t) := by
    have hs := sub_mem_double_box hy hx
    rwa [sub_sub_sub_cancel_right,show 2*(3*t) = 6*t by ring] at hs
  refine le_trans ?_ (Weak.Lower.contracted _ π q _ _)
  linarith only [h _ hd,he,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
