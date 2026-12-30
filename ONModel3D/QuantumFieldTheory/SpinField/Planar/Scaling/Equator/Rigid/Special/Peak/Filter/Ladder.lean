module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! Translation operators on individual radial eigenspaces. Their real
quadratic identity uses only the symmetric part of the commutators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Maps on the ambient space, indexed by the degree of the input.
The mixed relation is the polarization of the diagonal commutator. -/
structure Ladder (E : ℝ → Submodule ℂ H) where
  P : ℝ → Fin 3 → H →L[ℂ] H
  K : ℝ → Fin 3 → H →L[ℂ] H
  grade : ∀ {d x}, x ∈ E d → ∀ i, P d i x ∈ E (d+1)
  lower : ∀ {d x}, x ∈ E d → ∀ i, K d i x ∈ E (d-1)
  adjoint : ∀ d i, K d i = (P (d-1) i).adjoint
  commute : ∀ {d x}, x ∈ E d → ∀ i j,
    P (d+1) i (P d j x) = P (d+1) j (P d i x)
  diag : ∀ {d x}, x ∈ E d → ∀ i,
    K (d+1) i (P d i x) = P (d-1) i (K d i x) + (2*d : ℝ) • x
  mixed : ∀ {d x}, x ∈ E d → ∀ i j, i ≠ j →
    K (d+1) i (P d j x) + K (d+1) j (P d i x) =
      P (d-1) j (K d i x) + P (d-1) i (K d j x)

namespace Ladder

variable {E : ℝ → Submodule ℂ H} (L : Ladder E) {d : ℝ} {x : H}

theorem pair (d : ℝ) (i : Fin 3) (x y : H) :
    ⟪L.P (d-1) i x, y⟫_ℂ = ⟪x,L.K d i y⟫_ℂ := by
  rw [L.adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem pair_up (d : ℝ) (i : Fin 3) (x y : H) :
    ⟪L.P d i x,y⟫_ℂ = ⟪x,L.K (d+1) i y⟫_ℂ := by
  simpa only [add_sub_cancel_right] using L.pair (d+1) i x y

theorem real_pair (d : ℝ) (i : Fin 3) (x y : H) :
    ⟪L.P (d-1) i x,y⟫_ℝ = ⟪x,L.K d i y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, L.pair]

theorem real_pair_up (d : ℝ) (i : Fin 3) (x y : H) :
    ⟪L.P d i x,y⟫_ℝ = ⟪x,L.K (d+1) i y⟫_ℝ := by
  simpa only [add_sub_cancel_right] using L.real_pair (d+1) i x y

theorem norm_sq (hx : x ∈ E d) (i : Fin 3) :
    ‖L.P d i x‖^2 = 2*d * ‖x‖^2 + ‖L.K d i x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L.real_pair_up, L.diag hx, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ← real_inner_comm x,
    L.real_pair, real_inner_self_eq_norm_sq, add_comm]

theorem sum_norm (hx : x ∈ E d) :
    ∑ i, ‖L.P d i x‖^2 = 6*d * ‖x‖^2 + ∑ i, ‖L.K d i x‖^2 := by
  simp only [L.norm_sq hx, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem injective (hd : 0 < d) (hx : x ∈ E d) (i : Fin 3) (hz : L.P d i x = 0) :
    x = 0 := by
  by_contra h
  have ht := L.norm_sq hx i
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  have hn := norm_pos_iff.mpr h
  exact (ne_of_gt (by positivity : 0 < 2*d * ‖x‖^2 + ‖L.K d i x‖^2)) ht.symm

end Ladder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
