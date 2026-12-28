module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Replace.Product

/-! Replace the readings one at a time. The comparison uses only
products on the old probability space, also when the family is empty. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace

open MeasureTheory Filter Finset

variable {Ω I : Type} [Fintype I] {A U D : I → MeasurableSpace Ω}
    {B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : I → Ω → ℝ} {Y : Ω → ℝ} {η : ℝ}

theorem separate (ha : ∀ i, A i ≤ m) (hd : ∀ i, D i ≤ m)
    (hc : ∀ i j, j ≠ i → A j ≤ D i) (hu : ∀ i, U i ≤ A i)
    (hf : ∀ i, Measurable[A i] (f i)) (hF : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, Measurable[D i] Y) (hY : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1)
    (he : 0 < η) (h : ∀ i (g : Ω → ℝ), Measurable[D i] g →
      (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      (∫ x, ((μ[g | A i]) x - (μ[g | U i]) x)^2 ∂μ) < η^2) :
    |(∫ x, Y x * ∏ i, f i x ∂μ) - ∫ x, Y x * ∏ i, (μ[f i | U i]) x ∂μ| ≤
      Fintype.card I * η := by
  classical
  let p (s : Finset I) (j : I) := if j ∈ s then version μ (U j) (f j) else f j
  let r (s : Finset I) := ∫ x, Y x * ∏ j, p s j x ∂μ
  have step (i : I) (s : Finset I) (hi : i ∉ s) : |r s - r (insert i s)| ≤ η := by
    have hm (j) : Measurable[A j] (p s j) := by
      unfold p
      split
      · exact measurable_version.mono (hu j) le_rfl
      exact hf j
    have hp (j x) : p s j x ∈ Set.Icc (0:ℝ) 1 := by
      unfold p
      split
      · exact version_mem x
      exact hF j x
    have ht := replace_one (f := f) (U := U) (A := A) (D := D) i (ha i) (hd i) (hc i)
      (hu i) (hf i) (hF i) (hy i) hY he (h i) hm hp
    have eq (t : Finset I) : r t =
        ∫ x, (Y x * ∏ j ∈ univ.erase i, p t j x) * p t i x ∂μ := by
      simp only [mul_assoc,prod_erase_mul _ _ (mem_univ i),r]
    have hs (x) : (∏ j ∈ univ.erase i, p (insert i s) j x) =
        ∏ j ∈ univ.erase i, p s j x := by
      refine prod_congr rfl fun j hj => ?_
      simp only [p,mem_insert,(mem_erase.mp hj).1,false_or]
    rw [eq s,eq (insert i s)]
    simp only [hs,show p s i = f i from ite_eq_right hi,
      show p (insert i s) i = version μ (U i) (f i) from ite_eq_left (mem_insert_self _ _)]
    exact ht
  have telescope (s : Finset I) : |r ∅ - r s| ≤ s.card * η := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      refine (abs_sub_le _ (r s) _).trans ((add_le_add ih (step i s hi)).trans ?_)
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have h₀ : r ∅ = ∫ x, Y x * ∏ i, f i x ∂μ := by simp [r,p]
  have h₁ : r univ = ∫ x, Y x * ∏ i, (μ[f i | U i]) x ∂μ := by
    refine integral_congr_ae ?_
    have hv (i) := version_ae (μ := μ) ((hu i).trans (ha i)) ((hf i).mono (ha i) le_rfl) (hF i)
    filter_upwards [ae_all_iff.mpr hv] with x hx
    simp only [p,mem_univ,ite_true,hx]
  rw [← h₀,← h₁]
  exact telescope univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace
