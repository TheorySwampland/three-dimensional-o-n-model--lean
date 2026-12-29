module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Continuity

/-! Alternating products carry the determinant of two real pairings.
A pair of different operators acts by its symmetrization, while one
common operator simply moves both legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter UniformSpace
open scoped Topology InnerProductSpace TensorProduct

namespace Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def wedge (x y : H) : Space H :=
  (Real.sqrt 2)⁻¹ • (simple x y - simple y x)

theorem wedge_inner (x y z w : H) :
    ⟪wedge x y,wedge z w⟫_ℝ =
      ⟪x,z⟫_ℝ * ⟪y,w⟫_ℝ - ⟪x,w⟫_ℝ * ⟪y,z⟫_ℝ := by
  rw [wedge,wedge,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt zero_le_two,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [simple_inner]
  ring

theorem wedge_limit {X : Type*} {l : Filter X} {f g : X → H} {x y : H}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => wedge (f i) (g i)) l (𝓝 (wedge x y)) :=
  ((simple_limit hf hg).sub (simple_limit hg hf)).const_smul _

theorem both_wedge (A : H →L[ℝ] H) (x y : H) :
    both A A (wedge x y) = wedge (A x) (A y) := by
  rw [wedge,map_smul,map_sub,both_simple,both_simple]
  rfl

def mixed (A B : H →L[ℝ] H) := (1/2 : ℝ) • (both A B + both B A)

theorem mixed_wedge (A B : H →L[ℝ] H) (x y : H) :
    mixed A B (wedge x y) = (1/2 : ℝ) • (wedge (A x) (B y) + wedge (B x) (A y)) := by
  simp only [mixed,wedge,smul_apply,add_apply,
    map_smul,map_sub,both_simple]
  module

theorem mixed_bound (A B : H →L[ℝ] H) :
    ‖mixed A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (mixed A B).opNorm_le_bound (mul_nonneg A.opNorm_nonneg B.opNorm_nonneg) fun u => ?_
  rw [mixed,smul_apply,add_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he := (norm_add_le (both A B u) (both B A u)).trans
    (add_le_add ((both A B).le_of_opNorm_le (both_bound A B) u)
      ((both B A).le_of_opNorm_le (both_bound B A) u))
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem both_limit {X : Type*} {l : Filter X}
    {F G : X → H →L[ℝ] H} {A B : H →L[ℝ] H} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖F i‖ * ‖G i‖ ≤ C)
    (hf : ∀ x, Tendsto (fun i => F i x) l (𝓝 (A x)))
    (hg : ∀ y, Tendsto (fun i => G i y) l (𝓝 (B y))) (u : Space H) :
    Tendsto (fun i => both (F i) (G i) u) l (𝓝 (both A B u)) := by
  refine on_span (fun i => both (F i) (G i)) (both A B) (S := atoms H)
    (hb.mono fun i hi => (both_bound _ _).trans hi) ?_
    (show u ∈ (Submodule.span ℝ (atoms H)).topologicalClosure from by rw [total]; trivial)
  rintro _ ⟨x,y,rfl⟩
  simp only [both_simple]
  exact simple_limit (hf x) (hg y)

theorem mixed_limit {X : Type*} {l : Filter X}
    {F G : X → H →L[ℝ] H} {A B : H →L[ℝ] H} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖F i‖ * ‖G i‖ ≤ C)
    (hf : ∀ x, Tendsto (fun i => F i x) l (𝓝 (A x)))
    (hg : ∀ y, Tendsto (fun i => G i y) l (𝓝 (B y))) (u : Space H) :
    Tendsto (fun i => mixed (F i) (G i) u) l (𝓝 (mixed A B u)) := by
  have hc : ∀ᶠ i in l, ‖G i‖ * ‖F i‖ ≤ C := hb.mono fun _ hi => (mul_comm _ _).trans_le hi
  simp only [mixed,smul_apply,add_apply]
  exact ((both_limit hb hf hg u).add (both_limit hc hg hf u)).const_smul _

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
