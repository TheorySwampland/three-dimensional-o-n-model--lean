module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cascade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Propagate centered tests through a sequence of omitted-box predictions. The joints need only have the two specified adjacent marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {Ω X Y : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, Fintype (X i)] {n d k r t : ℕ} {E M : ℝ}
    {q : ∀ i, Law (X i)} {p : ∀ i, Law (Ω i)} {V : ∀ i, Ω i → Direction}
    {a : ∀ i, Ω i → X i} {b : ∀ i, Ω i → X (i+1)} {c : ∀ i, Ω i → Y i}
    {G : ∀ i, X i → Direction}

theorem recurrence (hr : 0 < r) (hE : 0 ≤ E) (hz : ∀ x, G 0 x = 0)
    (ha : ∀ i < n, ∀ g, (p i).mean (g ∘ a i) = (q i).mean g)
    (hb : ∀ i < n, ∀ g, (p i).mean (g ∘ b i) = (q (i+1)).mean g)
    (hV : ∀ i < n, Controlled (p i) (c i) (V i) k r M)
    (he : ∀ i < n, ∀ d ≤ k, BoundedJet (p i) d (order k r d) E
      (fun x => G (i+1) (b i x) -
        conditional (p i).mass (c i) (V i) (G i ∘ a i) x))
    (hd : d ≤ k) (ht : t ≤ n) :
    BoundedJet (q t) d (order k r d) (n * E * (1 + 2*M*M*n)^d) (G t) := by
  let u := fun d i => jetCost (q i) d (order k r d) (G i)
  rw [bounded_iff (order_pos _ _ hr)]
  refine accumulate (u := u) hE (by nlinarith [sq_nonneg M] : 0 ≤ 2*M*M) ?_ ?_ hd ht
  · intro j _
    dsimp only [u]
    rw [show G 0 = (fun _ => 0) from funext hz]
    exact zero_cost _ _ (order_pos _ _ hr)
  intro j hj i hi B hB hlow
  have hu : BoundedJet (p i) j (order k r j) (u j i) (G i ∘ a i) :=
    (bounded_pull (ha i hi) (order_pos _ _ hr) j (G i)).mpr
      (cost_bound _ _ (order_pos _ _ hr) _)
  have hl (l : ℕ) (hl : l < j) : BoundedJet (p i) l (order k r l) B (G i ∘ a i) :=
    (bounded_pull (ha i hi) (order_pos _ _ hr) l (G i)).mpr
      ((bounded_iff (order_pos _ _ hr)).mpr (hlow l hl))
  have hc := (hV i hi).apply hr hj hB hu hl
  have hh := (he i hi j hj).plus hc (order_pos _ _ hr)
  simp only [sub_add_cancel] at hh
  have hs := (bounded_pull (hb i hi) (order_pos _ _ hr) j (G (i+1))).mp hh
  exact (hs.cost (order_pos _ _ hr)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
