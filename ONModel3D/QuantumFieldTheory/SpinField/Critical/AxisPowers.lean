module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes

/-! Nonnegative smearing preserves the cross-axis comparison. Each
position in each power has its own site, so all collision patterns
survive the expansion, including powers of order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem weightedSpin_power_expansion (ν : ProbabilityMeasure (SpinConfiguration N))
    (S : Finset Site) (c : Site → ℝ) (i : Fin N) (n : ℕ) :
    (∫ η, weightedSpin S c η i ^ n ∂ν.toMeasure) =
      ∑ z : Fin n → ↥S, (∏ k, c (z k).val) * spinMoment ν (fun _ => i) (fun k => (z k).val) := by
  simpa only [Fin.prod_const] using
    integral_product_weightedSpin ν S (fun _ : Fin n => i) (fun _ => c)

theorem weightedSpin_two_powers (ν : ProbabilityMeasure (SpinConfiguration N))
    (S : Finset Site) (c : Site → ℝ) (i j : Fin N) (n m : ℕ) :
    (∫ η, weightedSpin S c η i ^ n * weightedSpin S c η j ^ m ∂ν.toMeasure) =
      ∑ z : Fin n → ↥S, ∑ w : Fin m → ↥S, ((∏ k, c (z k).val) * (∏ k, c (w k).val)) *
        spinMoment ν (Fin.append (fun _ : Fin n => i) (fun _ : Fin m => j))
          (Fin.append (fun k => (z k).val) (fun k => (w k).val)) := by
  let l := Fin.append (fun _ : Fin n => i) (fun _ : Fin m => j)
  have he (η : SpinConfiguration N) : (∏ k, weightedSpin S c η (l k)) =
      weightedSpin S c η i ^ n * weightedSpin S c η j ^ m := by
    simp only [l,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fin.prod_const]
  simp_rw [← he]
  rw [integral_product_weightedSpin ν S l (fun _ => c),
    ← (Fin.appendEquiv (α := ↥S) n m).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  change (∏ k, c (Fin.append z w k).val) * spinMoment ν l (fun k => (Fin.append z w k).val) = _
  have ht : (fun k => (Fin.append z w k).val) =
      Fin.append (fun k => (z k).val) (fun k => (w k).val) := by
    funext k
    cases k using Fin.addCases <;> simp
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,ht]
  rfl

theorem OppositeAxes.powers (h : OppositeAxes ν i j)
    (S : Finset Site) (c : Site → ℝ) (hc : ∀ x ∈ S, 0 ≤ c x) (n m : ℕ) :
    (∫ η, weightedSpin S c η i ^ n * weightedSpin S c η j ^ m ∂ν.toMeasure) ≤
      (∫ η, weightedSpin S c η i ^ n ∂ν.toMeasure) *
      (∫ η, weightedSpin S c η j ^ m ∂ν.toMeasure) := by
  rw [weightedSpin_two_powers,weightedSpin_power_expansion,weightedSpin_power_expansion,
    Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  have hc' (k : ℕ) (u : Fin k → ↥S) : 0 ≤ ∏ b, c (u b).val :=
    Finset.prod_nonneg fun b _ => hc _ (u b).property
  exact (mul_le_mul_of_nonneg_left (h n m (fun k => (z k).val) (fun k => (w k).val))
    (mul_nonneg (hc' n z) (hc' m w))).trans_eq (mul_mul_mul_comm _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
