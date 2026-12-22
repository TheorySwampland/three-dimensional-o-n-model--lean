module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Cut

/-! The arrival operator is positive and linear in a nonnegative
continuation. At the cut, every site outside the strict prefix retains
its original squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ} {a j : I} {u : List I} {f k : History I → ℝ≥0∞}

theorem arrival_mono (hq : 0 ≤ q)
    (h : ∀ t, 0 ≤ t 0 → t 0 ≤ q → (∀ x ∉ u, t 0 x = q x) → f t ≤ k t) :
    arrival g q a j u f ≤ arrival g q a j u k := by
  unfold arrival
  split
  · rename_i he
    apply ENNReal.div_le_div_right
    apply run_mono g _ _ (show 0 ≤ (initial q) 0 from hq)
    intro t ht ht' _ hp
    apply mul_le_mul_left
    apply h t ht ht'
    have hu : a :: (u ++ [j]).tail = u ++ [j] := by
      cases u with
      | nil => simp at he; simp [he]
      | cons _ _ => simp at he; simp [he]
    rw [hu,List.dropLast_append_of_ne_nil (by simp : [j] ≠ [])] at hp
    simpa [initial] using hp
  · exact le_rfl

theorem arrival_const_mul (q : I → ℝ) (a j : I) (u : List I) (c : ℝ≥0∞)
    (hf : Measurable f) :
    arrival g q a j u (fun t => c * f t) = c * arrival g q a j u f := by
  have hm : Measurable (fun t : History I => f t * ENNReal.ofReal (vacuum g (t 0))) :=
    hf.mul (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
  unfold arrival
  split
  · simp only [mul_assoc c,run_const_mul g _ _ c hm,mul_div_assoc]
  · rw [mul_zero]

theorem arrival_tsum {α : Type*} [Countable α] (q : I → ℝ) (a j : I) (u : List I)
    {F : α → History I → ℝ≥0∞} (hf : ∀ x, Measurable (F x)) :
    arrival g q a j u (fun t => ∑' x, F x t) = ∑' x, arrival g q a j u (F x) := by
  have hm (x : α) : Measurable (fun t : History I =>
      F x t * ENNReal.ofReal (vacuum g (t 0))) :=
    (hf x).mul (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
  by_cases he : (u ++ [j]).head? = some a
  · simp only [arrival,he,ite_true,← ENNReal.tsum_mul_right,run_tsum g _ _ hm,div_eq_mul_inv]
  · simp only [arrival,ite_eq_right he,tsum_zero]

theorem arrival_sum {α : Type*} (s : Finset α) (q : I → ℝ) (a j : I) (u : List I)
    {F : α → History I → ℝ≥0∞} (hf : ∀ x, Measurable (F x)) :
    arrival g q a j u (fun t => ∑ x ∈ s, F x t) = ∑ x ∈ s, arrival g q a j u (F x) := by
  have h := arrival_tsum g q a j u (F := fun x : ↥s => F x.val) (fun x => hf x.val)
  have ht (t) := Finset.sum_attach s (fun x => F x t)
  have hs := Finset.sum_attach s (fun x => arrival g q a j u (F x))
  simpa only [tsum_fintype,← Finset.attach_eq_univ,ht,hs] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
