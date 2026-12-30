module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Ladder
import Mathlib.Tactic.Module

/-! The antisymmetric commutator rotates the lowering operators. Only the
Jacobi relation with a repeated coordinate is needed for scalar tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ladder

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ℝ → Submodule ℂ H} (L : Ladder E) {d : ℝ} {x : H} {i j : Fin 3}

theorem lower_commute (hx : x ∈ E d) (i j : Fin 3) :
    L.K (d-1) i (L.K d j x) = L.K (d-1) j (L.K d i x) := by
  let v := L.K (d-1) i (L.K d j x) - L.K (d-1) j (L.K d i x)
  have hv : v ∈ E (d-1-1) := (E _).sub_mem
    (L.lower (L.lower hx j) i) (L.lower (L.lower hx i) j)
  have he := L.commute hv j i
  rw [sub_add_cancel] at he
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪v,_⟫_ℂ = 0
  rw [inner_sub_right, ← L.pair, ← L.pair, ← L.pair, ← L.pair, he, sub_self]

/-- Infinitesimal rotation on a single energy space. -/
def M (d : ℝ) (i j : Fin 3) : H →L[ℂ] H :=
  if i = j then 0 else (2:ℝ)⁻¹ •
    ((L.P (d-1) j).comp (L.K d i) - (L.K (d+1) i).comp (L.P d j))

theorem M_apply (hij : i ≠ j) (d : ℝ) (x : H) :
    L.M d i j x = (2:ℝ)⁻¹ • (L.P (d-1) j (L.K d i x) - L.K (d+1) i (L.P d j x)) := by
  rw [M, ite_eq_right hij]
  rfl

theorem off_diag (hij : i ≠ j) (d : ℝ) (x : H) :
    L.K (d+1) i (L.P d j x) = L.P (d-1) j (L.K d i x) - (2:ℝ) • L.M d i j x := by
  rw [L.M_apply hij, smul_smul, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul,
    sub_sub_cancel]

theorem skew (hx : x ∈ E d) (i j : Fin 3) : L.M d i j x = -L.M d j i x := by
  by_cases hij : i = j
  · subst j
    simp [M]
  rw [L.M_apply hij, L.M_apply (Ne.symm hij), ← smul_neg]
  exact congrArg ((2:ℝ)⁻¹ • ·) (by
    rw [eq_sub_of_add_eq (L.mixed hx i j hij)]
    abel)

theorem turn_lower (hx : x ∈ E d) (hij : i ≠ j) :
    L.M (d-1) i j (L.K d j x) = L.K d j (L.M d i j x) + L.K d i x := by
  have he := L.lower_commute (L.grade hx j) i j
  rw [add_sub_cancel_right] at he
  have hh := L.diag (L.lower hx i) j
  rw [sub_add_cancel] at hh
  rw [L.M_apply hij, L.M_apply hij, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
    map_sub, ← he, L.diag hx j, map_add, ContinuousLinearMap.map_smul_of_tower, hh, L.lower_commute hx i j]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ladder
end
