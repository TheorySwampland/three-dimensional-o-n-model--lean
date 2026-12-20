module

public import ONModel3D.StatisticalMechanics.Directional.Perturb
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators

/-! A pair of independent records has exceptional mass at most twice
the one-site bound, ising-ii/random.md, lines 86–91. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

theorem product_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (f k : ι → κ → ℝ)
    (g : ι → Prop) (h : κ → Prop) [DecidablePred g] [DecidablePred h]
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) (hf : ∀ i j, 0 ≤ f i j)
    {b c ε : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hfk : ∀ i j, f i j ≤ k i j + c + (if g i ∧ h j then 0 else 1))
    (hk : (∑ i, p i * ∑ j, q j * (k i j)^2) ≤ b^2)
    (hg : (∑ i, p i * (if g i then 0 else 1)) ≤ ε)
    (hh : (∑ j, q j * (if h j then 0 else 1)) ≤ ε) :
    (∑ i, p i * ∑ j, q j * (f i j)^2) ≤ (b+c+Real.sqrt (2*ε))^2 := by
  let w (z : ι × κ) := p z.1 * q z.2
  have hw (z) : 0 ≤ w z := mul_nonneg (hp _) (hq _)
  have hw1 : ∑ z, w z = 1 := by
    simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, hq1, mul_one, hp1]
  have unpack (F : ι × κ → ℝ) :
      (∑ z, w z * F z) = ∑ i, p i * ∑ j, q j * F (i,j) := by
    simp only [w, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  have marg (u : ι → ℝ) (v : κ → ℝ) :
      (∑ z, w z * (u z.1 + v z.2)) = (∑ i, p i * u i) + ∑ j, q j * v j := by
    rw [unpack]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, hp1, one_mul]
  rw [← unpack (fun z => (f z.1 z.2)^2)]
  refine perturb_sq_le w (fun z => f z.1 z.2) (fun z => k z.1 z.2)
    (fun z => g z.1 ∧ h z.2) hw hw1 (fun z => hf _ _) hb hc (Real.sqrt_nonneg _)
    (fun z => hfk _ _) ?_ ?_
  · rw [unpack]
    exact hk
  · rw [Real.sq_sqrt (mul_nonneg zero_le_two he), two_mul]
    calc
      _ ≤ ∑ z, w z * ((if g z.1 then 0 else 1) + (if h z.2 then 0 else 1)) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw z)
        by_cases hg' : g z.1 <;> by_cases hh' : h z.2 <;> simp [hg', hh']
      _ = (∑ i, p i * (if g i then 0 else 1)) + (∑ j, q j * (if h j then 0 else 1)) :=
        marg (fun i => if g i then 0 else 1) (fun j => if h j then 0 else 1)
      _ ≤ _ := add_le_add hg hh

end QFTModel.ONModel3D.StatisticalMechanics.Directional
