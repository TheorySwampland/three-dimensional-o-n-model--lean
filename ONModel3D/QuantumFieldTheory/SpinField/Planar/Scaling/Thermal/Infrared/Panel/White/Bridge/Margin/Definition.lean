module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Gap
import Mathlib.Tactic.Positivity

/-! Clearance is a condition on the two panels and the exact revealed
record. Passing to smaller supports or revealing fewer pins preserves it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge

open StatisticalMechanics Finset

structure Clear (R : ℕ) (U V A : Finset Site) : Prop where
  avoid : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ A, z ∉ move x (box R) ∧ z ∉ move y (box R)
  apart : ∀ x ∈ U, ∀ y ∈ V, 2*(R:ℝ)+1 < dist x y

variable {R : ℕ} {U V A U' V' A' : Finset Site}

theorem Clear.disjoint (h : Clear R U V A) : Disjoint U V := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hh := h.apart x hx x hx'
  rw [dist_self] at hh
  exact hh.not_ge (by positivity)

theorem Clear.mono (h : Clear R U V A) (hu : U' ⊆ U) (hv : V' ⊆ V) (ha : A' ⊆ A) :
    Clear R U' V' A' :=
  ⟨fun x hx y hy z hz => h.avoid x (hu hx) y (hv hy) z (ha hz),
    fun x hx y hy => h.apart x (hu hx) y (hv hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge
end
