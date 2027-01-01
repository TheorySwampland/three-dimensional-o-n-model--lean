module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense

/-! Read the terminal coefficient at the moment required by the actual signed rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open UniqueCFT.Report (Law)

variable {Ω X Y Z : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, Fintype (X i)] {n r k : ℕ}
    {E M N B H L P δ : ℝ}
    {q : ∀ i, Law (X i)} {p : ∀ i, Law (Ω i)} {V : ∀ i, Ω i → Direction}
    {a : ∀ i, Ω i → X i} {b : ∀ i, Ω i → X (i+1)} {c : ∀ i, Ω i → Y i}
    {e : ∀ i, X i → Z i} {A G W : ∀ i, X i → Direction}

theorem end_read (hr : 0 < r) (hE : 0 ≤ E) (hB : 0 < B)
    (hz : ∀ x, A 0 x = 0)
    (ha : ∀ i < n, ∀ g, (p i).mean (g ∘ a i) = (q i).mean g)
    (hb : ∀ i < n, ∀ g, (p i).mean (g ∘ b i) = (q (i+1)).mean g)
    (hV : ∀ i < n, Controlled (p i) (c i) (V i) k r M)
    (he : ∀ i < n, ∀ j ≤ k, BoundedJet (p i) j (order k r j) E
      (fun x => A (i+1) (b i x) -
        conditional (p i).mass (c i) (V i) (A i ∘ a i) x))
    (ht : A n = conditional (q n).mass (e n) (W n) (G n))
    (hw : ∀ x, constantCoeff (W n x) = 1)
    (hm : BoundedJet (q n) k (2*(2*r)) H (W n))
    (hn : BoundedJet (q n) k (2*r) N (fun x => (project univ (q n).mass (e n) (W n) x)⁻¹))
    {v : Direction} (hf : BoundedJet (q n) k (2*(2*r)) B (fun x => G n x - v))
    {u : ℕ → ℝ} (hp : ∀ D, BoundedJet (q n) k r D (G n) → |u n| ≤ P * D)
    (hl : ∀ i < n, |u (i+1) - u i| ≤ L) :
    |u 0| ≤ bill k n E M N B H L P := by
  have hj := recurrence hr hE hz ha hb hV he (le_refl k) (le_refl n)
  rw [ht,show order k r k = r by simp [order]] at hj
  have hv := hp _ (terminal hr hB hw hm hn hj hf)
  have hs : |u 0-u n| ≤ n * L := by
    rw [abs_sub_comm,← sum_range_sub u]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range,nsmul_eq_mul] using
      (sum_le_card_nsmul (range n) (fun i => |u (i+1)-u i|) L
        (fun i hi => hl i (mem_range.mp hi)))
  have heq : |u 0| ≤ |u 0-u n|+|u n| := by
    simpa only [sub_zero] using abs_sub_le (u 0) (u n) (0:ℝ)
  exact heq.trans (add_le_add hs hv)

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
