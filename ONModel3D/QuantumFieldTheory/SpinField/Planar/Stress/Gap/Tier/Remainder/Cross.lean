module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.AllAxes
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Conjugation of the infinitesimal rotations by the flux half turn -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

open scoped Matrix

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x : E} {m : ℕ} {z u : Space} {T : Module.End ℝ E}

def axialCross (z u : Space) : Space := WithLp.toLp 2 (z.ofLp ⨯₃ u.ofLp)

theorem cross_perp (z u : Space) : ⟪z,axialCross z u⟫_ℝ = 0 := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp [axialCross]

theorem cross_twice (hz : ‖z‖ = 1) (u : Space) :
    axialCross z (axialCross z u) = ⟪z,u⟫_ℝ • z - u := by
  have hh : z.ofLp ⬝ᵥ z.ofLp = 1 := by
    have he : ⟪z,z⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hz,one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    simpa using he
  have hu : z.ofLp ⬝ᵥ u.ofLp = ⟪z,u⟫_ℝ := by
    rw [real_inner_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  unfold axialCross
  simp only [cross_cross_eq_smul_sub_smul',hh,hu,one_smul,
    WithLp.toLp_sub,WithLp.toLp_smul,WithLp.toLp_ofLp]

theorem along_add (A : Action E) (z u : Space) :
    along A (z+u) = along A z + along A u := by
  simp only [along,PiLp.add_apply,add_smul]
  abel

theorem along_sub (A : Action E) (z u : Space) :
    along A (z-u) = along A z - along A u := by
  simp only [along,PiLp.sub_apply,sub_smul]
  abel

theorem along_smul (A : Action E) (s : ℝ) (z : Space) :
    along A (s • z) = s • along A z := by
  simp only [along,PiLp.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem bracket (h : A.Law) (z u : Space) (x : E) :
    along A z (along A u x) - along A u (along A z x) = -along A (axialCross z u) x := by
  have h₀ : A.T 1 (A.T 2 x) - A.T 2 (A.T 1 x) = -A.T 0 x := h.bracket 1 2 x
  have h₁ : A.T 2 (A.T 0 x) - A.T 0 (A.T 2 x) = -A.T 1 x := h.bracket 2 0 x
  have h₂ : A.T 0 (A.T 1 x) - A.T 1 (A.T 0 x) = -A.T 2 x := h.bracket 0 1 x
  simp only [along,axialCross,WithLp.ofLp_toLp,cross_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul]
  linear_combination (norm := module)
    (z 1*u 2-z 2*u 1) • h₀ + (z 2*u 0-z 0*u 2) • h₁ + (z 0*u 1-z 1*u 0) • h₂

theorem rotor_commute (m : ℕ) (T : Module.End ℝ E) (x : E) :
    rotor m T (T x) = T (rotor m T x) := by
  match m with
  | 0 => rfl
  | 1 => rw [rotor_one,rotor_one,map_smul]
  | 2 => rw [rotor_two,rotor_two,map_add,map_smul]
  | 3 => simp only [rotor_three,map_add,map_smul]
  | 4 => simp only [rotor_four,map_add,map_smul]
  | _+5 => exact (map_zero T).symm

section Level

variable [FiniteDimensional ℝ V] (h : A.Law) (hb : A.Radial B)
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (hs : ∀ y ∈ V, A.Spin m y)
    (hm : m ≤ 4)
include h hb hv hs hm

theorem perpendicular (hz : ‖z‖ = 1) (hu : ⟪z,u⟫_ℝ = 0) (hx : x ∈ V) :
    rotor m (along A z) (along A u x) = -along A u (rotor m (along A z) x) := by
  refine cross_turn (N := -along A (axialCross z u)) (along_mem hv _) (along_mem hv _) ?_ ?_
    (along_relation h hb hv hs hm hz) hm hx
  · intro y
    rw [LinearMap.neg_apply]
    exact (sub_eq_iff_eq_add'.mp (bracket h z u y))
  · intro y
    have he := bracket h z (axialCross z u) y
    rw [cross_twice hz,hu,zero_smul,zero_sub,← neg_one_smul ℝ u,along_smul,
      neg_one_smul,LinearMap.neg_apply,neg_neg] at he
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg]
    linear_combination (norm := module) -he

theorem conjugation (hz : ‖z‖ = 1) (u : Space) (hx : x ∈ V) :
    rotor m (along A z) (along A u x) = along A (turn z u) (rotor m (along A z) x) := by
  have he : ⟪z,u-⟪z,u⟫_ℝ • z⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz]
    ring
  have hp := perpendicular h hb hv hs hm hz he hx
  simp only [along_sub,along_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,rotor_commute] at hp
  rw [turn_formula hz,along_sub,along_add,along_smul]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
  linear_combination (norm := module) hp

end Level
end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
