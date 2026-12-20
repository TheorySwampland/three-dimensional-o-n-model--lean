module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropySplit

/-! The exterior current fixes an insertion in the interior graph. We
compare first moments on each fibre before summing, so the inequality
extends to exterior tests without any assumption on the interface law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

variable {I B C E : Type} [Fintype I] [Fintype B] [Fintype C] [Fintype E] {A : E → ℝ}

theorem mass_split_insertion (e : B ⊕ C ≃ E) (q : E → Charge I) (A : E → ℝ)
    (k : Arrow B → ℕ) (n : Arrow C → ℕ) :
    mass q A 1 ((splitCounts e).symm (k,n)) =
      (weight (rate (A ∘ e ∘ Sum.inl)) k *
        partition (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr) 1 / partition q A 1) *
      mass (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
        (monomial (direction (q ∘ e ∘ Sum.inl)) k) n := by
  rw [mass,sector_split,one_mul,mass]
  have hp := (partition_pos (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr) 1).ne'
  rw [div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ hp]

omit [Fintype B] [Fintype C] [Fintype E] in
theorem count_split_inr (e : B ⊕ C ≃ E) (c : C) (k : Arrow B → ℕ) (n : Arrow C → ℕ) :
    count ((splitCounts e).symm (k,n)) (e (.inr c)) = count n c := by
  have he (m : Arrow E → ℕ) : count m (e (.inr c)) = count (splitCounts e m).2 c := rfl
  rw [he,Equiv.apply_symm_apply]

theorem split_fibre_count_lower (e : B ⊕ C ≃ E) (q : E → Charge I)
    (ha : ∀ i, 0 ≤ A i) (c : C) (k : Arrow B → ℕ) :
    A (e (.inr c)) * fourier (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr) (q (e (.inr c))) *
      (∑' n, mass q A 1 ((splitCounts e).symm (k,n))) ≤
      ∑' n, (count ((splitCounts e).symm (k,n)) (e (.inr c)) : ℝ) *
        mass q A 1 ((splitCounts e).symm (k,n)) := by
  let r := q ∘ e ∘ Sum.inr
  let D := A ∘ e ∘ Sum.inr
  let p := monomial (direction (q ∘ e ∘ Sum.inl)) k
  let w := weight (rate (A ∘ e ∘ Sum.inl)) k * partition r D 1 / partition q A 1
  have hd (i : C) : 0 ≤ D i := ha _
  have hw : 0 ≤ w := div_nonneg (mul_nonneg
    (weight_nonneg (rate_nonneg fun i => ha (e (.inl i))) k)
    (partition_pos _ _ _).le) (partition_pos _ _ _).le
  have he (n) : mass q A 1 ((splitCounts e).symm (k,n)) = w * mass r D p n :=
    mass_split_insertion e q A k n
  simp only [he,count_split_inr]
  have ht (n : Arrow C → ℕ) : (count n c : ℝ) * (w * mass r D p n) =
      w * ((count n c : ℝ) * mass r D p n) := mul_left_comm _ _ _
  simp only [ht]
  rw [((hasSum_mass r D p).mul_left w).tsum_eq,
    ((hasSum_count_product r D p c).mul_left w).tsum_eq]
  change D c * fourier r D (r c) * (w * fourier r D p) ≤ _
  rw [mul_left_comm _ w,mul_assoc (D c) (fourier r D (r c))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fourier_product_lower r hd p (r c)) (hd c)) hw

theorem split_count_lower (e : B ⊕ C ≃ E) (q : E → Charge I)
    (ha : ∀ i, 0 ≤ A i) (c : C) {F : (Arrow E → ℕ) → ℝ}
    (hf : ∀ m, F m ∈ Set.Icc (0:ℝ) 1)
    (hout : ∀ m n, (splitCounts e m).1 = (splitCounts e n).1 → F m = F n) :
    A (e (.inr c)) * fourier (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr) (q (e (.inr c))) *
      (∫ m, F m ∂(law q ha).toMeasure) ≤
      ∫ m, F m * (count m (e (.inr c)) : ℝ) ∂(law q ha).toMeasure := by
  let a := e (.inr c)
  let g := fun m => F m * mass q A 1 m
  let v := fun m => F m * (count m a : ℝ) * mass q A 1 m
  have hm := mass_nonneg q ha 1
  have hc (m : Arrow E → ℕ) : 0 ≤ (count m a : ℝ) := Nat.cast_nonneg _
  have hs : Summable g :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hf m).1 (hm m))
      (fun m => mul_le_of_le_one_left (hm m) (hf m).2) (hasSum_mass_one q A).summable
  have ht : Summable v :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (hf m).1 (hc m)) (hm m))
      (fun m => mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hc m) (hf m).2) (hm m))
      (hasSum_count_product q A 1 a).summable
  have hu := integral_of_weighted_sum (law_singleton q ha) hm (fun m => (hf m).1) hs.hasSum
  have hw := integral_of_weighted_sum (law_singleton q ha) hm
    (fun m => mul_nonneg (hf m).1 (hc m)) ht.hasSum
  let φ := (splitCounts e).symm
  have hg : Summable (g ∘ φ) := hs.comp_injective φ.injective
  have hv : Summable (v ∘ φ) := ht.comp_injective φ.injective
  change _ ≤ ∫ m, F m * (count m a : ℝ) ∂(law q ha).toMeasure
  rw [hu.2,hw.2,← φ.tsum_eq g,← φ.tsum_eq v]
  change _ * (∑' u, (g ∘ φ) u) ≤ ∑' u, (v ∘ φ) u
  rw [hg.tsum_prod,hv.tsum_prod,← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (hg.prod.mul_left _) hv.prod
  intro k
  have he (n : Arrow C → ℕ) : F (φ (k,n)) = F (φ (k,0)) :=
    hout _ _ (by simp only [φ,Equiv.apply_symm_apply])
  simp only [Function.comp_apply,g,v,he,mul_assoc,tsum_mul_left]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left (split_fibre_count_lower e q ha c k) (hf (φ (k,0))).1

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
