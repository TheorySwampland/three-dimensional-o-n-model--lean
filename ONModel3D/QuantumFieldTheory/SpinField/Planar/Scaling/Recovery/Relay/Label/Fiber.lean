module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation

/-! Within each retained digit cell, redraw from the same weighted
reference law. The probability vector is valid even on null cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory

variable {X K I : Type*} [MeasurableSpace X] {ρ : Measure X}
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {a : X → K} {g : X → I} {w : X → ℝ}

omit [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem weighted_mark_total (g : X → I) (x : X) : ∑ i, mark g i x = 1 := by
  classical
  rw [sum_eq_single (g x)]
  · simp [mark]
  · intro i _ hi
    simp [mark,Ne.symm hi]
  · simp

private theorem mark_norm {U V : Type*} (b : U → V) (j : V) (x : U) : ‖mark b j x‖ ≤ 1 :=
  (Real.norm_of_nonneg (mark_unit b j x).1).trans_le (mark_unit b j x).2

def weightedMark (ρ : Measure X) (w : X → ℝ) (a : X → K) (g : X → I)
    (fallback : I) (k : K) (i : I) : ℝ :=
  let m := ∫ x, w x * mark a k x ∂ρ
  if m = 0 then mark (fun _ : Unit => fallback) i ()
  else (∫ x, (w x * mark a k x) * mark g i x ∂ρ) / m

omit [Fintype K] in
theorem weightedMark_probability (ha : Measurable a) (hg : Measurable g) (hw : Integrable w ρ)
    (hw₀ : ∀ x, 0 ≤ w x) (fallback : I) (k : K) :
    (∀ i, 0 ≤ weightedMark ρ w a g fallback k i) ∧
      ∑ i, weightedMark ρ w a g fallback k i = 1 := by
  let M := ∫ x, w x * mark a k x ∂ρ
  let N (i : I) := ∫ x, (w x * mark a k x) * mark g i x ∂ρ
  have hm : 0 ≤ M := integral_nonneg fun x => mul_nonneg (hw₀ x) (mark_unit a k x).1
  have hn (i : I) : 0 ≤ N i := integral_nonneg fun x =>
    mul_nonneg (mul_nonneg (hw₀ x) (mark_unit a k x).1) (mark_unit g i x).1
  have hInt (i : I) : Integrable (fun x => (w x * mark a k x) * mark g i x) ρ :=
    (hw.mul_bdd (mark_measurable ha k).aestronglyMeasurable (.of_forall fun x => mark_norm a k x)).mul_bdd
      (mark_measurable hg i).aestronglyMeasurable (.of_forall fun x => mark_norm g i x)
  have hsum : ∑ i, N i = M := by
    unfold N M
    rw [← integral_finsetSum _ (fun i _ => hInt i)]
    exact integral_congr_ae (.of_forall fun x => by
      change (∑ i, (w x * mark a k x) * mark g i x) = w x * mark a k x
      rw [← mul_sum,weighted_mark_total,mul_one])
  change (∀ i, 0 ≤ if M = 0 then mark (fun _ : Unit => fallback) i () else N i/M) ∧
    (∑ i, if M = 0 then mark (fun _ : Unit => fallback) i () else N i/M) = 1
  by_cases h : M = 0
  · simp only [ite_eq_left h]
    exact ⟨fun i => (mark_unit _ i ()).1,weighted_mark_total _ ()⟩
  simp only [ite_eq_right h]
  refine ⟨fun i => div_nonneg (hn i) hm,?_⟩
  rw [← sum_div,hsum,div_self h]

omit [Fintype K] [Fintype I] in
theorem weightedMark_mass (ha : Measurable a) (hg : Measurable g)
    (hw₀ : ∀ x, 0 ≤ w x) (hw : Integrable w ρ) (fallback : I) (k : K) (i : I) :
    (∫ x, w x * mark a k x ∂ρ) * weightedMark ρ w a g fallback k i =
      ∫ x, (w x * mark a k x) * mark g i x ∂ρ := by
  let M := ∫ x, w x * mark a k x ∂ρ
  let N := ∫ x, (w x * mark a k x) * mark g i x ∂ρ
  change M * (if M = 0 then mark (fun _ : Unit => fallback) i () else N/M) = N
  by_cases h : M = 0
  · simp only [h,ite_true,zero_mul]
    have hW := hw.mul_bdd (mark_measurable ha k).aestronglyMeasurable (.of_forall fun x => mark_norm a k x)
    have hN := hW.mul_bdd (mark_measurable hg i).aestronglyMeasurable (.of_forall fun x => mark_norm g i x)
    have hwN : N ≤ M := integral_mono hN hW fun x =>
      mul_le_of_le_one_right (mul_nonneg (hw₀ x) (mark_unit a k x).1) (mark_unit g i x).2
    have hn : 0 ≤ N := integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (hw₀ x) (mark_unit a k x).1) (mark_unit g i x).1
    exact (le_antisymm (hwN.trans_eq h) hn).symm
  rw [ite_eq_right h,mul_div_cancel₀ _ h]

omit [Fintype I] in
theorem weightedMark_test (ha : Measurable a) (hg : Measurable g)
    (hw₀ : ∀ x, 0 ≤ w x) (hw : Integrable w ρ) (fallback : I) (i : I) {t : X → ℝ}
    (ht : Function.FactorsThrough t a) :
    (∫ x, t x * w x * mark g i x ∂ρ) =
      ∫ x, t x * w x * weightedMark ρ w a g fallback (a x) i ∂ρ := by
  obtain ⟨s,rfl⟩ := (Function.factorsThrough_iff t).mp ht
  let q (k : K) := weightedMark ρ w a g fallback k i
  have hwk (k : K) := hw.mul_bdd (mark_measurable ha k).aestronglyMeasurable (.of_forall fun x => mark_norm a k x)
  have hu (x : X) : (s ∘ a) x * w x * mark g i x =
      ∑ k, s k * ((w x * mark a k x) * mark g i x) := by
    classical
    symm
    rw [sum_eq_single (a x)]
    · simp [mark,mul_assoc]
    · intro k _ hk
      simp [mark,Ne.symm hk]
    · simp
  have hv (x : X) : (s ∘ a) x * w x * q (a x) =
      ∑ k, (s k * q k) * (w x * mark a k x) := by
    classical
    symm
    rw [sum_eq_single (a x)]
    · simp [mark,mul_right_comm]
    · intro k _ hk
      simp [mark,Ne.symm hk]
    · simp
  simp_rw [hu]
  change (∫ x, ∑ k, s k * ((w x * mark a k x) * mark g i x) ∂ρ) =
    ∫ x, (s ∘ a) x * w x * q (a x) ∂ρ
  simp_rw [hv]
  rw [integral_finsetSum _ (fun k _ => ((hwk k).mul_bdd
    (mark_measurable hg i).aestronglyMeasurable (.of_forall fun x => mark_norm g i x)).const_mul _),
    integral_finsetSum _ (fun k _ => (hwk k).const_mul _)]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul,integral_const_mul,← weightedMark_mass ha hg hw₀ hw fallback k i]
  change s k * ((∫ x, w x * mark a k x ∂ρ) * q k) = _
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
