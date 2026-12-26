module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Action
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Sum

/-! The correction of order at least two as a difference of two deterministic tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Partition Terminal

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b : ℝ} {R r k n : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {S : Finset Site} {T : Finset (Fin n)}

namespace Basis

variable (P : Basis M k b)

theorem matrix_read {Ω : Type} (hS : M.whole ⊆ S) (Q : Site → Ω → ℝ) (x : ↥S) (σ : Ω) :
    ∑ y : ↥S, P.matrix S x y * Q y.val σ = P.projected Q x.val σ := by
  unfold matrix
  rw [sum_coe_sort S (fun y => P.lowKernel x.val y * Q y σ), P.projected_eq]
  refine (sum_subset hS (fun y _ hy => ?_)).symm
  exact mul_eq_zero_of_left (by_contra fun he => hy (P.kernel_support he).2) _

theorem matrix_pass {Ω : Type} (hS : M.whole ⊆ S) (Q : Site → Ω → ℝ)
    (T : Finset (Fin n)) (x : Fin n → ↥S) :
    combine (fun _ : Fin n => univ) (fun e => Action.pass (P.matrix S) Tᶜ e (x e))
      (fun _ y => Q y.val) =
        fun e => Q (x e).val - if e ∈ T then 0 else P.projected Q (x e).val := by
  funext e σ
  by_cases he : e ∈ T
  · simp [combine, Action.pass, he, Action.eye, ite_mul]
  · simp only [combine, Action.pass, mem_compl, he, not_false_eq_true, ite_true, sub_mul,
      sum_sub_distrib, P.matrix_read hS Q, Action.eye, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_false, Pi.sub_apply]

/-- The posterior functional disappears from the correction above order one. -/
theorem correction_eq (hS : M.whole ⊆ S) (hn : 2 ≤ n)
    (E : (SpinConfiguration N → ℝ) → ℝ) (T : Finset (Fin n)) (x : Fin n → ↥S) :
    correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T (fun e => (x e).val) =
      (act (Action.pass (P.matrix S) Tᶜ) (zero i j ν R S (r := n)) - zero i j ν R S (r := n)) x := by
  let a : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨a⟩
  let : Zero ↥S := ⟨x a⟩
  have h := cumulant_sum (fun _ : Fin n => univ)
    (fun e => Action.pass (P.matrix S) Tᶜ e (x e))
    (Q := fun _ y => signalAt i j ν R y.val) expectation_state (Mirror.state_one ν)
      (fun _ y => signal_bound i j ν R y.val)
  rw [Fintype.piFinset_univ, P.matrix_pass hS] at h
  simp only [correction, ite_eq_right (show n ≠ 1 by omega), add_zero, h]
  rfl

theorem pass_mask (T : Finset (Fin n)) (x : Fin n → ↥S)
    (hx : ∀ e ∉ T, (x e).val ∈ M.whole)
    {F G : (Fin n → ↥S) → ℝ} (he : ∀ y, (∀ e ∉ T, (y e).val ∈ M.whole) → F y = G y) :
    (act (Action.pass (P.matrix S) Tᶜ) F - F) x =
      (act (Action.pass (P.matrix S) Tᶜ) G - G) x := by
  simp only [Pi.sub_apply, he x hx, act]
  refine congrArg (· - G x) (sum_congr rfl fun y _ => ?_)
  by_cases hy : ∀ e ∉ T, (y e).val ∈ M.whole
  · rw [he y hy]
  push Not at hy
  obtain ⟨e, he, hy⟩ := hy
  have hxy : x e ≠ y e := fun h => hy (h ▸ hx e he)
  have hz : P.matrix S (x e) (y e) = 0 := by_contra fun h => hy (P.kernel_support h).2
  have hp : Action.pass (P.matrix S) Tᶜ e (x e) (y e) = 0 := by
    simp [Action.pass, Action.eye, he, hxy, hz]
  rw [prod_eq_zero (mem_univ e) hp, zero_mul, zero_mul]

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
