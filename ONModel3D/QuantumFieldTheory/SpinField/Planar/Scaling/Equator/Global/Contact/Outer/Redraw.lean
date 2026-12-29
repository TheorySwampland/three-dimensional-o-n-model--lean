module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Block
import Mathlib.Tactic.Ring

/-! # Reconstructing two classical records from finite labels

The conditional quantum matrices are averaged with the joint law.
The likelihood ratio is averaged with the product of the marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open Matrix

variable {X K A : Type} [Fintype X] [Fintype K] [Fintype A] [DecidableEq K]

omit [Fintype K] [Fintype A] in
private theorem mean_apply (f : X → K) (w : X → ℝ) (H : X → Matrix A A ℝ)
    (k : K) (i j : A) :
    mean f w H k i j = mean f w (fun x => H x i j) k := by
  simp only [mean, weighted, Matrix.smul_apply, Matrix.sum_apply]

omit [Fintype K] [Fintype A] in
private theorem mean_pos (f : X → K) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {H : X → Matrix A A ℝ} (hH : ∀ x, (H x).PosSemidef) (k : K) :
    (mean f w H k).PosSemidef := by
  exact (posSemidef_sum _ fun x _ => (hH x).smul (hw x)).smul
    (inv_nonneg.mpr (mass_nonneg f hw k))

omit [Fintype K] in
private theorem mean_trace (f : X → K) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {H : X → Matrix A A ℝ} (hH : ∀ x, (H x).trace = 1) (k : K) :
    (mean f w H k).trace ≤ 1 := by
  have hm : (weighted f w H k).trace = mass f w k := by
    simp only [weighted, trace_sum, trace_smul, smul_eq_mul, hH, mul_one, mass]
  rw [mean, trace_smul, smul_eq_mul, hm]
  rcases (mass_nonneg f hw k).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact zero_le_one
  exact (inv_mul_cancel₀ h.ne').le

private theorem mean_entry_error {f : X → K} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (H : X → Matrix A A ℝ) (G : K → Matrix A A ℝ) :
    (∑ x, w x * (∑ i, ∑ j, |H x i j - mean f w H (f x) i j|)) ≤
      2 * ∑ x, w x * (∑ i, ∑ j, |H x i j - G (f x) i j|) := by
  have hswap (h : X → A → A → ℝ) :
      (∑ x, w x * (∑ i, ∑ j, h x i j)) = ∑ i, ∑ j, ∑ x, w x * h x i j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, hswap, Finset.mul_sum]
  simp_rw [Finset.mul_sum, mean_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simpa only [Finset.mul_sum] using mean_error (f := f) hw (fun x => H x i j) (fun k => G k i j)

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

/-- Compare the actual record with a redraw from a reference law on
each label. The likelihood ratio error carries no matrix dimension. -/
theorem close {f : U × V → K} {p q r : U × V → ℝ}
    {H : U × V → Matrix (I × J) (I × J) ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, p x = q x * r x)
    (hH : ∀ x, (H x).PosSemidef) (ht : ∀ x, (H x).trace = 1)
    (G : K → Matrix (I × J) (I × J) ℝ) (g : K → ℝ) :
    Channel.Close
      (2 * (∑ x, p x * (∑ i, ∑ j, |H x i j - G (f x) i j|)) +
        2 * (∑ x, q x * |r x - g (f x)|))
      (block fun x => p x • H x)
      (block fun x => (q x / mass f q (f x)) • weighted f p H (f x)) := by
  let M (x : U × V) := mean f p H (f x)
  let s (x : U × V) := q x * mean f q r (f x)
  have hs (x : U × V) : s x • M x =
      (q x / mass f q (f x)) • weighted f p H (f x) := by
    have hm : weighted f q r (f x) = mass f p (f x) := by
      simp only [weighted, smul_eq_mul, ← hr, mass]
    have he : s x = (q x / mass f q (f x)) * mass f p (f x) := by
      simp only [s, mean, smul_eq_mul, hm, div_eq_mul_inv, mul_assoc]
    rw [he, mul_smul]
    dsimp only [M]
    rw [mass_smul_mean hp]
  have h₁ := block_close (fun x => p x • H x) (fun x => p x • M x)
  have h₁' : Channel.Close (2 * ∑ x, p x * (∑ i, ∑ j, |H x i j - G (f x) i j|))
      (block fun x => p x • H x) (block fun x => p x • M x) := by
    apply h₁.mono
    simpa only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (hp _),
      ← Finset.mul_sum, M] using mean_entry_error hp H G
  have h₂ := block_weight_close p s (fun x => mean_pos f hp hH (f x))
    (fun x => mean_trace f hp ht (f x))
  have h₂' : Channel.Close (2 * ∑ x, q x * |r x - g (f x)|)
      (block fun x => p x • M x) (block fun x => s x • M x) := by
    apply h₂.mono
    simpa only [s, hr, ← mul_sub, abs_mul, abs_of_nonneg (hq _)] using mean_error hq r g
  simpa only [hs] using h₁'.trans h₂'

omit [DecidableEq U] [DecidableEq V] in
/-- The likelihood ratio against the product of the actual marginals
recovers the joint weights, including at a zero marginal. -/
theorem factor_ratio {p : U × V → ℝ} {pu : U → ℝ} {pv : V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ u, pu u = ∑ v, p (u,v)) (hv : ∀ v, pv v = ∑ u, p (u,v))
    (x : U × V) : p x = pu x.1 * pv x.2 * (p x / (pu x.1 * pv x.2)) := by
  by_cases hx : pu x.1 * pv x.2 = 0
  · have hle : p x ≤ 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · rw [hu] at h
        exact (Finset.single_le_sum (fun j _ => hp (x.1,j)) (Finset.mem_univ x.2)).trans_eq h
      rw [hv] at h
      exact (Finset.single_le_sum (fun i _ => hp (i,x.2)) (Finset.mem_univ x.1)).trans_eq h
    rw [le_antisymm hle (hp x), zero_div, mul_zero]
  rw [mul_comm (pu x.1 * pv x.2), div_mul_cancel₀ _ hx]

/-- The redraw for a product reference is the independent redraw of
the two rings, each given its own label. -/
theorem close_product {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂]
    (a : U → K₁) (b : V → K₂) {p r : U × V → ℝ} {pu : U → ℝ} {pv : V → ℝ}
    {H : U × V → Matrix (I × J) (I × J) ℝ}
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ u, 0 ≤ pu u) (hv : ∀ v, 0 ≤ pv v)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x)
    (hH : ∀ x, (H x).PosSemidef) (ht : ∀ x, (H x).trace = 1)
    (G : K₁ × K₂ → Matrix (I × J) (I × J) ℝ) (g : K₁ × K₂ → ℝ) :
    let f := Prod.map a b
    Channel.Close
      (2 * (∑ x, p x * (∑ i, ∑ j, |H x i j - G (f x) i j|)) +
        2 * (∑ x, pu x.1 * pv x.2 * |r x - g (f x)|))
      (block fun x => p x • H x)
      (block fun x => ((pu x.1 / mass a pu (a x.1)) * (pv x.2 / mass b pv (b x.2))) •
        weighted f p H (f x)) := by
  have hrw (x : U × V) :
      (pu x.1 * pv x.2) / mass (Prod.map a b) (fun y => pu y.1 * pv y.2) (Prod.map a b x) =
        (pu x.1 / mass a pu (a x.1)) * (pv x.2 / mass b pv (b x.2)) := by
    rw [mass_prod, div_mul_div_comm]
    rfl
  simpa only [hrw] using close (f := Prod.map a b) hp
    (q := fun x => pu x.1 * pv x.2) (fun x => mul_nonneg (hu x.1) (hv x.2)) hr hH ht G g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
