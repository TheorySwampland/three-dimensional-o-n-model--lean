module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An identity for closed triples in one positive degree. The two orders
of the mixed commutator cancel the infinitesimal rotation, leaving a
sum of squared norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ladder

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ℝ → Submodule ℂ H} (L : Ladder E) {d : ℝ} {u : Fin 3 → H}

/-- Closure in a single radial layer. -/
def Closed (d : ℝ) (u : Fin 3 → H) : Prop :=
  ∀ i j, L.P d i (u j) = L.P d j (u i)

theorem real_pair_down (d : ℝ) (i : Fin 3) (x y : H) :
    ⟪x,L.P (d-1) i y⟫_ℝ = ⟪L.K d i x,y⟫_ℝ := by
  rw [real_inner_comm _ x, L.real_pair, real_inner_comm]

private theorem closed_pair (hu : ∀ i, u i ∈ E d) (hc : L.Closed d u) (i j : Fin 3) :
    ‖L.P d j (u i)‖^2 + ⟪L.P d i (u i),L.P d j (u j)⟫_ℝ =
      ⟪L.K d i (u i),L.K d j (u j)⟫_ℝ + ⟪L.K d j (u i),L.K d i (u j)⟫_ℝ +
        if i = j then 4*d * ‖u i‖^2 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, real_inner_self_eq_norm_sq, L.norm_sq (hu i)]
    ring
  have he := congrArg (fun z => ⟪u i,z⟫_ℝ) (L.mixed (hu j) j i (Ne.symm hij))
  simp only [inner_add_right, ← L.real_pair_up, L.real_pair_down] at he
  rw [hc i j, real_inner_self_eq_norm_sq] at he
  rwa [ite_eq_right hij, add_zero]

omit [CompleteSpace H] in
private theorem trace_sq (v : Fin 3 → H) :
    ∑ i, ∑ j, ⟪v i,v j⟫_ℝ = ‖∑ i, v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

omit [CompleteSpace H] in
private theorem skew_sq (v : Fin 3 → Fin 3 → H) :
    ∑ i, ∑ j, ‖v i j - v j i‖^2 =
      2 * ((∑ i, ∑ j, ‖v i j‖^2) - ∑ i, ∑ j, ⟪v i j,v j i⟫_ℝ) := by
  have he : (∑ i, ∑ j, ‖v j i‖^2) = ∑ i, ∑ j, ‖v i j‖^2 := Finset.sum_comm
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [he]
  ring

/-- The contracted lowering controls every component on the closed subspace. -/
theorem closed_identity (hu : ∀ i, u i ∈ E d) (hc : L.Closed d u) :
    ‖∑ i, L.K d i (u i)‖^2 =
      2*d * (∑ i, ‖u i‖^2) + ‖∑ i, L.P d i (u i)‖^2 +
        (∑ i, ∑ j, ‖L.K d j (u i) - L.K d i (u j)‖^2) / 2 := by
  have he := congrArg (fun f : Fin 3 → Fin 3 → ℝ => ∑ i, ∑ j, f i j)
    (funext fun i => funext fun j => L.closed_pair hu hc i j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  rw [trace_sq (fun i => L.P d i (u i)), trace_sq (fun i => L.K d i (u i))] at he
  have hm (i : Fin 3) := L.sum_norm (hu i)
  simp only [hm, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  rw [skew_sq (fun i j => L.K d j (u i))]
  linarith only [he]

theorem closed_zero (hd : 0 < d) (hu : ∀ i, u i ∈ E d) (hc : L.Closed d u)
    (hz : ∑ i, L.K d i (u i) = 0) : ∀ i, u i = 0 := by
  have he := L.closed_identity hu hc
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  intro i
  by_contra h
  have hs : 0 < ∑ j, ‖u j‖^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
      pow_pos (norm_pos_iff.mpr h) 2⟩
  have hp : 0 < 2*d * (∑ j, ‖u j‖^2) := mul_pos (by positivity) hs
  have ht := add_pos_of_pos_of_nonneg hp (sq_nonneg ‖∑ j, L.P d j (u j)‖)
  have hk : 0 ≤ (∑ j, ∑ k, ‖L.K d k (u j) - L.K d j (u k)‖^2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num)
  exact (ne_of_gt (add_pos_of_pos_of_nonneg ht hk)) he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ladder
end
