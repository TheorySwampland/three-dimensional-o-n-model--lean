module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Clock

/-! The one-cell recursion after integration. The price is allowed
to vary over sites and includes just one incoming leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {B : Finset Site} {m l L : ℕ}
    {p : Site → ℝ} {t o : Site} {F : Clock Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

def Separated (F : Clock Ω) (μ : Measure Ω) (t : Site) (B : Finset Site)
    (m l : ℕ) (p : Site → ℝ) : Prop :=
  ∀ x : Fin m → Site, (∀ i, x i ∈ B) →
    Pairwise (fun i j => (l:ℝ) ≤ dist (x i) (x j)) → (∀ i, (l:ℝ) ≤ dist (x i) t) →
      (∫ s, ∏ i, F.w (x i) s ∂μ) ≤ ∑ i, p (x i)

theorem tuple_integral (hm : 0 < m) (hp : ∀ x ∈ B, 0 ≤ p x)
    (h : Separated F μ t B m l p) :
    let g := fun s => tuples B m l (away l t (fun x => F.w x s))
    Integrable g μ ∧
      (∫ s, g s ∂μ) ≤ (m:ℝ) * (B.card:ℝ)^(m-1) * ∑ x ∈ B, p x := by
  let G (x : Fin m → ↥B) (s : Ω) :=
    if separated l x ∧ ∀ i, (l:ℝ) ≤ dist (x i).val t then ∏ i, F.w (x i).val s else 0
  have he (s : Ω) : tuples B m l (away l t (fun x => F.w x s)) =
      ∑ x, G x s := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hs : separated l x
    · by_cases hd : ∀ i, (l:ℝ) ≤ dist (x i).val t
      · simp [G,hs,hd,away]
      simp only [G,hs,hd,and_false,ite_true,ite_false]
      push Not at hd
      obtain ⟨i,hi⟩ := hd
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [away,hi])
    simp [G,hs]
  have hg (x : Fin m → ↥B) (_ : x ∈ Finset.univ) : Integrable (G x) μ := by
    unfold G
    split
    · exact F.integrable_prod μ (fun i => (x i).val)
    · exact integrable_zero _ _ _
  simp only [he,integral_finsetSum _ hg]
  refine ⟨integrable_finsetSum _ hg,le_trans (Finset.sum_le_sum
    (g := fun x => ∑ i, p (x i).val) (fun x _ => ?_)) ?_⟩
  · unfold G
    split
    · next hx => exact h (fun i => (x i).val) (fun i => (x i).property) hx.1 hx.2
    · rw [integral_zero]
      exact Finset.sum_nonneg fun i _ => hp _ (x i).property
  cases m with
  | zero => omega
  | succ m => simpa only [Nat.cast_succ,Nat.add_sub_cancel] using (sum_price B p m).le

theorem step (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m)
    (hp : ∀ x ∈ cube o (L*(2*l)), 0 ≤ p x)
    (h : Separated F μ t (cube o (L*(2*l))) m l p) :
    F.power μ (cube o (L*(2*l))) m ≤
      penalty m * (∑ i : Fin 3 → Fin L, F.power μ (cell o (2*l) i) m) +
      4^m * ((m:ℝ) * (((L:ℝ)*(2*l))^3)^(m-1) * ∑ x ∈ cube o (L*(2*l)), p x) := by
  obtain ⟨hi,ht⟩ := tuple_integral hm hp h
  rw [cube_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at ht
  have hc (i : Fin 3 → Fin L) (_ : i ∈ Finset.univ) :=
    F.integrable_power μ (cell o (2*l) i) m
  have hu := integral_mono (F.integrable_power μ (cube o (L*(2*l))) m)
    (((integrable_finsetSum _ hc).const_mul (penalty m)).add (hi.const_mul (4^m)))
    (fun s => split hL hl hm (fun x _ => (F.bound x s).1) t)
  simp only [Pi.add_apply] at hu
  rw [integral_add ((integrable_finsetSum _ hc).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ hc] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
