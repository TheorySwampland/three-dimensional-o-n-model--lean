module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Translate

/-! A common description of physical coordinates for the two
target graphs. A change of center inside the same window keeps
the field outside and preserves the permitted physical jumps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (cube place)
open Current.Twist.Row.Jump (tile mean)

variable {I E : Type} [Fintype E] [DecidableEq I] {N u t : ℕ}

structure Frame (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I)
    (S : Finset I) (p : I → Site) (w : Site) (u : ℕ) : Prop where
  position : ∀ x, cube w u x → p (π x) = x.val - w
  preimage : ∀ x, p (π x) ∈ box u → p (π x) = x.val - w
  recover : ∀ i, p i ∈ box u → π (place N w (p i)) = i
  apart : ∀ i ∈ S, p i ∉ box u
  jump : ∀ i j, G.jump i j ≠ 0 → p j ∈ box u → ‖p i - p j‖ = 1

variable {G : NonGaussian.Bridge.Graph I E} {π : ↥(box N) → I}
    {S : Finset I} {p : I → Site} {w z : Site}

theorem Frame.shift (h : Frame G π S p w u) (hz : ‖z‖ + t ≤ (u:ℝ)) :
    Frame G π S (fun x => p x-z) (w+z) t := by
  have up (i : I) (hi : p i-z ∈ box t) : p i ∈ box u :=
    mem_box_norm.mpr ((norm_le_norm_sub_add (p i) z).trans
      ((add_le_add (mem_box_norm.mp hi) le_rfl).trans (by rwa [add_comm])))
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun i hi => ?_,fun i hi h' => h.apart i hi (up i h'),?_⟩
  · rw [h.position x (Linear.cube_shift hz hx),sub_sub]
  · rw [h.preimage x (up _ hx),sub_sub]
  · have he : place N (w+z) (p i-z) = place N w (p i) := by
      simp only [place,show w+z+(p i-z) = w+p i by abel]
    rw [he]
    exact h.recover i (up i hi)
  · intro i j he hj
    rw [sub_sub_sub_cancel_right]
    exact h.jump _ _ he (up j hj)

theorem Frame.restrict (h : Frame G π S p w u) (ht : t ≤ u) :
    Frame G π S p w t :=
  ⟨fun x hx => h.position x (Cut.box_subset ht hx),
    fun x hx => h.preimage x (Cut.box_subset ht hx),
    fun i hi => h.recover i (Cut.box_subset ht hi),
    fun i hi hm => h.apart i hi (Cut.box_subset ht hm),
    fun i j he hj => h.jump i j he (Cut.box_subset ht hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
