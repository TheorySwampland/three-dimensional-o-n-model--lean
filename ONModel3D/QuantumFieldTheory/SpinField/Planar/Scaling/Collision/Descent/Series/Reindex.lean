module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Support

/-! After inserting q fixed negative short legs, the total number m
of such legs must be at least q. Neutrality and the missing short
edge leave three independent edge counts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable

theorem series_box (d : ℕ) (F : Data Bool) (x y u v : ℂ) (q : ℕ) :
    series d F x y u v [] (List.replicate q false) = box d F q (monomial x y u v) := by
  simp only [series, addSource, Descent.insert, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, Finset.mul_sum, box, monomial, row, List.replicate_add, mul_assoc]

private def rectangle (d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.range (2*d+1)
  R ×ˢ R ×ˢ R ×ˢ R

private def indices (d : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.range (d+1)).sigma fun j => Finset.range (d-j+1) ×ˢ Finset.range (d-j+1)

variable {d : ℕ} {F : Data Bool}

private theorem supported (h : Strip d F) (q : ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℂ) :
    box d F q A =
      ∑ a ∈ (rectangle d).filter (fun a => a.2.2.2 ≤ d ∧ a.2.2.1 ≤ d ∧
        a.2.1 ≤ a.2.2.1 ∧ a.2.2.2 + a.2.1 = a.2.2.1 + (a.1 + q)),
        A a.2.2.2 a.2.1 a.2.2.1 a.1 * F (row a.2.2.2 a.2.1) (row a.2.2.1 (a.1 + q)) := by
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans ?_
  · rintro ⟨l, n, k, i⟩ ha hn
    have he : i > d ∨ k > d ∨ n > k ∨ l + q > i ∨ i + n ≠ k + (l + q) := by
      by_contra hall
      apply hn
      exact Finset.mem_filter.mpr ⟨ha, by dsimp only; omega⟩
    refine mul_eq_zero_of_right _ ?_
    rw [h.symmetric.real]
    change (entry F i n k (l+q) : ℂ) = 0
    rw [h.entry_zero he, Complex.ofReal_zero]
  · simp only [rectangle, Finset.sum_product, box]

theorem Strip.reindex (h : Strip d F) (q : ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℂ) :
    box d F q A = triangle d (fun j m n => if q ≤ m then
      A (j+m) n (j+n) (m-q) * F (row (j+m) n) (row (j+n) m) else 0) := by
  have flat (B : ℕ → ℕ → ℕ → ℂ) :
      triangle d B = ∑ a ∈ indices d, B a.1 a.2.1 a.2.2 := by
    simp only [indices, Finset.sum_sigma, Finset.sum_product, triangle]
  rw [supported h, flat, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun a _ => ⟨a.2.2.1 - a.2.1, a.1 + q, a.2.1⟩)
    (fun b _ => (b.2.1 - q, b.2.2, b.1 + b.2.2, b.1 + b.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, n, k, i⟩ ha
    simp only [rectangle, indices, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
      Finset.mem_range] at ha ⊢
    omega
  · rintro ⟨j, m, n⟩ hb
    simp only [rectangle, indices, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
      Finset.mem_range] at hb ⊢
    omega
  · rintro ⟨l, n, k, i⟩ ha
    simp only [Finset.mem_filter, Prod.mk.injEq, true_and] at ha ⊢
    omega
  · rintro ⟨j, m, n⟩ hb
    have hq : q ≤ m := (Finset.mem_filter.mp hb).2
    simp only [Nat.add_sub_cancel, Nat.sub_add_cancel hq]
  · rintro ⟨l, n, k, i⟩ ha
    simp only [Finset.mem_filter] at ha
    have hi : k - n + (l+q) = i := by omega
    have hk : k - n + n = k := by omega
    simp only [hi, hk, Nat.add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
