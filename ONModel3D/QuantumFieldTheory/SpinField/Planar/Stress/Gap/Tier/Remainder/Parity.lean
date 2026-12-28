module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Polynomial

/-! # Perpendicular generators and the low-spin half turns

If the square of the adjoint action of T on M is minus M, the
commutator with the annihilating polynomial vanishes on the level.
Expanding one more commutator gives the anticommutator with the
half-turn polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x y : E} {i : Fin 3} {m : ℕ} {T M N : Module.End ℝ E}

/-- The polynomial with the permitted axial weights as its roots. -/
def relation (m : ℕ) (T : Module.End ℝ E) (x : E) : E :=
  match m with
  | 0 => T x
  | 1 => T (T x) + (1/4:ℝ) • x
  | 2 => T (T (T x)) + T x
  | 3 => T (T (T (T x))) + (5/2:ℝ) • T (T x) + (9/16:ℝ) • x
  | 4 => T (T (T (T (T x)))) + (5:ℝ) • T (T (T x)) + (4:ℝ) • T x
  | _ => 0

theorem axis_relation (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hx : x ∈ V) (hs : A.Spin m x) (hm : m ≤ 4) (i : Fin 3) :
    relation m (A.T i) x = 0 := by
  interval_cases m
  · exact hb.scalar_of_spin_zero h hs i
  · exact eq_neg_iff_add_eq_zero.mp (spinor_axis h hb hv hx hs i)
  · exact eq_neg_iff_add_eq_zero.mp (vector_axis h hb hv hx hs i)
  · exact fourth h hb hv hx hs i
  · exact fifth h hb hv hx hs i

theorem cross_turn (hT : ∀ y ∈ V, T y ∈ V) (hM : ∀ y ∈ V, M y ∈ V)
    (h₁ : ∀ y, T (M y) = M (T y) + N y) (h₂ : ∀ y, T (N y) = N (T y) - M y)
    (hz : ∀ y ∈ V, relation m T y = 0) (hm : m ≤ 4) (hx : x ∈ V) :
    rotor m T (M x) = - M (rotor m T x) := by
  have he (y : E) (hy : y ∈ V) : relation m T (M y) = M (relation m T y) := by
    rw [hz _ (hM _ hy),hz _ hy,map_zero]
  have h₃ := congrArg T (he x hx)
  have h₄ := he _ (hT x hx)
  interval_cases m <;>
    simp only [relation,rotor_zero,rotor_one,rotor_two,rotor_three,rotor_four,
      h₁,h₂,map_add,map_sub,map_smul] at h₃ h₄ ⊢
  · linear_combination (norm := module) -(2:ℝ) • h₃ + (2:ℝ) • h₄
  · linear_combination (norm := module) -(2:ℝ) • h₃ + (2:ℝ) • h₄
  · linear_combination (norm := module) -(4/3:ℝ) • h₃ + (4/3:ℝ) • h₄
  · linear_combination (norm := module) -(2/3:ℝ) • h₃ + (2/3:ℝ) • h₄
  · linear_combination (norm := module) -(4/15:ℝ) • h₃ + (4/15:ℝ) • h₄

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
