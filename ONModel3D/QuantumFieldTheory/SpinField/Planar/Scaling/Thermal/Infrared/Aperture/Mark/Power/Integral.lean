module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Double

/-! A two-endpoint recursion on any finite clock measure.
There is no reciprocal row mass in the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Encounter Relative NearLeg MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {F : Relative.Clock Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {B : Finset Site} {o a b : Site} {l m L i j s n v k : ℕ} {f : Site → ℝ}


variable {W : ℝ}

def Apart (F : Relative.Clock Ω) (μ : Measure Ω) (a b : Site) (B : Finset Site)
    (m l : ℕ) (W : ℝ) : Prop :=
  ∀ x : Fin m → Site, (∀ i, x i ∈ B) →
    Pairwise (fun i j => (l:ℝ) ≤ dist (x i) (x j)) → (∀ i, (l:ℝ) ≤ dist (x i) a) →
      (∀ i, (l:ℝ) ≤ dist (x i) b) → (∫ s, ∏ i, F.w (x i) s ∂μ) ≤ W

private theorem integrate (hw : 0 ≤ W) (h : Apart F μ a b B m l W) :
    let g := fun s => tuples B m l (away l a (away l b (fun x => F.w x s)))
    Integrable g μ ∧ (∫ s, g s ∂μ) ≤ (B.card:ℝ)^m * W := by
  let G (x : Fin m → ↥B) (s : Ω) :=
    if separated l x ∧ (∀ i, (l:ℝ) ≤ dist (x i).val a) ∧ ∀ i, (l:ℝ) ≤ dist (x i).val b
    then ∏ i, F.w (x i).val s else 0
  have he (s : Ω) : tuples B m l (away l a (away l b (fun x => F.w x s))) =
      ∑ x, G x s := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hs : separated l x
    · by_cases ha : ∀ i, (l:ℝ) ≤ dist (x i).val a
      · by_cases hb : ∀ i, (l:ℝ) ≤ dist (x i).val b
        · simp [G,hs,ha,hb,away]
        simp only [G,hs,ha,hb,and_false,ite_true,ite_false]
        push Not at hb
        obtain ⟨i,hi⟩ := hb
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [away,ha,hi])
      simp only [G,hs,ha,false_and,and_false,ite_true,ite_false]
      push Not at ha
      obtain ⟨i,hi⟩ := ha
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [away,hi])
    simp [G,hs]
  have hg (x : Fin m → ↥B) (_ : x ∈ Finset.univ) : Integrable (G x) μ := by
    unfold G
    split
    · exact F.integrable_prod μ (fun i => (x i).val)
    · exact integrable_zero _ _ _
  simp only [he,integral_finsetSum _ hg]
  refine ⟨integrable_finsetSum _ hg,(Finset.sum_le_card_nsmul _ _ W fun x _ => ?_).trans_eq ?_⟩
  · unfold G
    split
    · next hx => exact h (fun i => (x i).val) (fun i => (x i).property) hx.1 hx.2.1 hx.2.2
    rw [integral_zero]
    exact hw
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow]

theorem step (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m) (hw : 0 ≤ W)
    (h : Apart F μ a b (cube o (L*(2*l))) m l W) :
    F.power μ (cube o (L*(2*l))) m ≤
      penalty m * (∑ i : Fin 3 → Fin L, F.power μ (cell o (2*l) i) m) +
      4^m * (((cube o (L*(2*l))).card:ℝ)^m * W) := by
  obtain ⟨hi,ht⟩ := integrate hw h
  have hc (i : Fin 3 → Fin L) (_ : i ∈ Finset.univ) :=
    F.integrable_power μ (cell o (2*l) i) m
  have hu := integral_mono (F.integrable_power μ (cube o (L*(2*l))) m)
    (((integrable_finsetSum _ hc).const_mul (penalty m)).add (hi.const_mul (4^m)))
    (fun s => separate hL hl hm (fun x _ => (F.bound x s).1) a b)
  simp only [Pi.add_apply] at hu
  rw [integral_add ((integrable_finsetSum _ hc).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ hc] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
