module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Ratio

/-! For a word on untouched vertices the deleted and full graphs have the same integration variables. Partition comparison increases the normalized word mass, including positive readings of its final table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {q r : I → ℝ}

omit [Fintype I] in
theorem hold_pair {j : I} {h k : History I} (he : k 0 = q * h 0)
    (hj : q j = 1) (hh : 0 ≤ h 0) (hh' : h 0 ≤ 1)
    {f f' : History I → ℝ≥0∞}
    (hl : ∀ v u : History I, u 0 = q * v 0 → 0 ≤ v 0 → v 0 ≤ 1 → f v ≤ f' u) :
    hold j f h ≤ hold j f' k := by
  have h₀ : k 0 j = h 0 j := by rw [he,Pi.mul_apply,hj,one_mul]
  rw [hold,hold,h₀]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht =>
    hl _ _ ?_ (record_nonneg hh ht.1.le) ((record_le ht.2.le).trans hh')
  funext i
  by_cases hi : i = j
  · subst i
    simp only [record_zero,Function.update_self,Pi.mul_apply,hj,one_mul]
  simp only [record_zero,Function.update_of_ne hi,he,Pi.mul_apply]

omit [Fintype I] in
theorem run_pair {a b : I} {h k : History I} {w : List I} (he : k 0 = q * h 0)
    (hw : ∀ i ∈ a :: w, q i = 1) (hb : q b = 1) (hh : 0 ≤ h 0) (hh' : h 0 ≤ 1)
    {f f' : History I → ℝ≥0∞}
    (hl : ∀ v u : History I, u 0 = q * v 0 → 0 ≤ v 0 → v 0 ≤ 1 → f v ≤ f' u) :
    run g a w (hold b f) h ≤ run g a w (hold b f') k := by
  induction w generalizing a h k with
  | nil => exact hold_pair he hb hh hh' hl
  | cons j w ih =>
    rw [run_cons,run_cons]
    refine mul_le_mul_right (hold_pair he (hw _ List.mem_cons_self) hh hh' ?_) _
    intro u v huv hu hu'
    exact ih huv (List.forall_mem_cons.mp hw).2 hu hu'

theorem read_div (r : I → ℝ) (a b : I) (w : List I) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    run g a w (Marked.endCost g b F) (initial r) / ENNReal.ofReal (vacuum g r) =
      run g a w (hold b (fun h => (ENNReal.ofReal (vacuum g r))⁻¹ * Marked.cost g F h))
        (initial r) := by
  rw [ENNReal.div_eq_inv_mul,← run_const_mul g a w _ (Marked.measurable_endCost g b hf)]
  exact congrArg (fun f => run g a w f (initial r))
    (funext fun h => (hold_const_mul b _ (Marked.measurable_cost g hf) h).symm)

theorem read_mono {a b : I} {w : List I} (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hw : ∀ i ∈ w, q i = 1) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F)
    (hm : ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → F r ≤ F (q*r)) :
    Marked.read g 1 a b F w ≤ Marked.read g q a b F w := by
  cases w with
  | nil => exact le_rfl
  | cons i w =>
    rw [Marked.read,Marked.read]
    split
    · rename_i h
      rw [read_div g _ _ _ _ hf,read_div g _ _ _ _ hf]
      refine run_pair g (q := q) (mul_one q).symm hw (hw b (h.2 ▸ finish_mem i w))
        zero_le_one le_rfl ?_
      intro v u hu hv hv'
      rw [Marked.cost,Marked.cost,hu,← mul_assoc,← mul_assoc]
      exact mul_le_mul' (vacuum_fraction g hq hQ hv hv') (hm _ hv hv')
    · exact le_rfl

theorem ordinary_mono {a b : I} {w : List I} (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hw : ∀ i ∈ w, q i = 1) :
    ordinary g 1 a b w ≤ ordinary g q a b w := by
  rw [← Marked.read_one,← Marked.read_one]
  exact read_mono g hq hQ hw measurable_const fun _ _ _ => le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
