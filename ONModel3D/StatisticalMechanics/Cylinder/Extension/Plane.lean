module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Link

/-! Identify a common charge turn with the rotations used to define the Casimir. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

def potential (N L : ℕ+) (β : ℝ) : C(Layer N L, ℝ) :=
  ⟨fun s => β * horizontal s, continuous_const.mul Vacuum.continuous_horizontal⟩

theorem potential_apply (β : ℝ) (s : Layer N L) : potential N L β s = β * horizontal s := rfl

theorem invariant (N L : ℕ+) (β : ℝ) : Charge.Invariant (potential N L β) := by
  intro U s
  simp only [potential_apply, horizontal, Charge.rotateLayer_apply, U.inner_map_map]

def turn (h : i ≠ j) : Turn N := (Charge.plane h).turn

theorem rotates (h : i ≠ j) (u : ℝ) (s : Layer N L) :
    Rotates (Casimir.rot h u) s (Charge.rotateLayer (fun _ => (turn h).rotation u) s) := by
  intro x
  rw [Charge.rotateLayer_apply, Turn.rotation_apply, Turn.rotate, Casimir.rot_val]
  funext k
  by_cases hi : k = i
  · subst k
    rw [Casimir.plane_first h]
    simp [turn, Charge.plane_op, PiLp.add_apply, PiLp.smul_apply, h.symm]
    ring
  by_cases hj : k = j
  · subst k
    rw [Casimir.plane_second h]
    simp [turn, Charge.plane_op, PiLp.add_apply, PiLp.smul_apply, h.symm]
    ring
  rw [Casimir.plane_other hi hj]
  simp [turn, Charge.plane_op, PiLp.add_apply, PiLp.smul_apply, hi, hj]

theorem turned_copy {R : Action N d} {p : Option Momentum}
    {F : Carrier d →ₗ[ℂ] Wave N L} (hF : IsCopy β b R p E F)
    (h : i ≠ j) (u : ℝ) (v : Carrier d) :
    Charge.turned ((turn h).rotation (-u)) (F v) = F (R (Casimir.rot h u) v) := by
  refine ContinuousMap.ext fun s => ?_
  have ht := hF.1 _ s _ (rotates h (-u) s) (R (Casimir.rot h u) v)
  rw [Casimir.rot_neg, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self] at ht
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
