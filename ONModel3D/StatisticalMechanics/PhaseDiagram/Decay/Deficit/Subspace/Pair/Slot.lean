module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Area
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Result

/-! Applying the covariance row estimate to either of the two slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {β η C A b ε : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

def other (a : Fin 2) : {i // i ≠ a} := ⟨a.rev, by fin_cases a <;> decide⟩

def otherEquiv (a : Fin 2) (V : Type) : ({i // i ≠ a} → V) ≃ V where
  toFun f := f (other a)
  invFun x _ := x
  left_inv f := funext fun j => congrArg f (by
    refine Subtype.ext ?_
    obtain ⟨j,hj⟩ := j
    change a.rev = j
    fin_cases a <;> fin_cases j <;> first | rfl | exact absurd rfl hj)
  right_inv _ := rfl

theorem pair_slot (h : Setting β ν i j) (hR : 1 ≤ R) {S : Finset Site}
    (a : Fin 2) (x : ↥S) (y : {i // i ≠ a} → ↥S) :
    Tensor.slot a (zero i j ν R S) x y =
      covariance i j ν R x.val ((otherEquiv a ↥S) y).val := by
  rw [Tensor.slot, pair_eq h hR]
  fin_cases a
  · rfl
  · exact cov_symm _ _ _ _ _ _

theorem Basis.pair_slot_square (P : Basis M k b) (h : Setting β ν i j) (a : Fin 2) :
    size (act (Action.changeAt (P.matrix M.whole) a) (zero i j ν R M.whole))^2 =
      ∑ x ∈ M.whole, ∑ y ∈ M.whole,
        (∑ z ∈ M.whole, P.lowKernel x z * covariance i j ν R z y)^2 := by
  rw [Action.change_size_sq, ← sum_coe_sort M.whole]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort M.whole, ← (otherEquiv a ↥M.whole).sum_comp]
  refine sum_congr rfl fun y _ => congrArg (· ^ 2) ?_
  rw [← sum_coe_sort M.whole]
  refine sum_congr rfl fun z _ => ?_
  rw [pair_slot h M.scales.radius, mul_comm]
  rfl

theorem Basis.correction_pair (P : Basis M k b) (h : Setting β ν i j)
    (hp : Pairing M.whole R η C (covariance i j ν R)) (hη : η ≤ 1/20)
    (E : (SpinConfiguration N → ℝ) → ℝ) :
    Terminal.area A R r p (∅ : Finset (Fin 2))
      (Terminal.correction (state ν.toMeasure) E (signalAt i j ν R)
        (P.projected (signalAt i j ν R)) ∅) ≤
      2 * Real.sqrt (((M.B:ℝ)+1) * (pairCost b C * (r:ℝ)^((A+2)*(3*ε+4*η)))) := by
  have hh (a : Fin 2) : size (act (Action.changeAt (P.matrix M.whole) a) (zero i j ν R M.whole)) ≤
      Real.sqrt (((M.B:ℝ)+1) * (pairCost b C * (r:ℝ)^((A+2)*(3*ε+4*η)))) :=
    Real.le_sqrt_of_sq_le ((P.pair_slot_square h a).trans_le (P.pair_square hp hη))
  simpa only [Nat.cast_ofNat] using P.correction_low Subset.rfl M.covers le_rfl E
    (Real.sqrt_nonneg _) hh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
