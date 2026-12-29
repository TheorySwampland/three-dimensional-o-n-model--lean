module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Facet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Increasing every side by the finite horizontal extension

Each intermediate polygon has one additional inclined generator.
The extra fee for each such generator is quadratic in the horizontal
extension, so the full difference can be compared at its true length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {S : Finset Sweep.Site → ℝ} {M K l h r q : ℝ} {n : ℕ}

theorem partial_fee (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hn : 2 ≤ n) (hl : 0 < l) (hr : l ≤ r) (hh : 0 < h)
    (hK : 0 ≤ K) (hp : (l/4)^2 * TwoSided.pressure S (Step.halfDisk (l/4)) 0 ≤ K)
    (k : ℕ) (hk : k < n) :
    let A := partialBody n k l h r
    let B := rounded n l r
    elongated S A h - elongated S A 0 ≤ elongated S B h - elongated S B 0 +
      k * (π*(3*h)^2 * (K/(l/4)^2)) := by
  induction k with
  | zero =>
    simp only [partial_zero,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ k ih =>
    obtain ⟨a,x,ha,hm,hu,hi⟩ := facet hn hl hr hh.le hk
    have hw : Slant (partialBody n k l h r) (partialBody n (k+1) l h r) a x h (l/4) :=
      ⟨ha,hh,by positivity,convex_body _ _,convex_body _ _,hm,hu,hi⟩
    refine (hw.mixed hs he (window_partial ..) (open_body _ _)
      (window_partial ..) (open_body _ _) hK hp).trans ?_
    rw [Nat.cast_succ, add_mul,one_mul,← add_assoc]
    exact add_le_add (ih (by omega)) le_rfl

theorem polygon_increment (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hn : 2 ≤ n) (hl : 0 < l) (hr : l ≤ r) (hh : 0 < h)
    (hK : 0 ≤ K) (hp : (l/4)^2 * TwoSided.pressure S (Step.halfDisk (l/4)) 0 ≤ K) :
    average S (rounded n (l+h) r) - average S (rounded n l r) ≤
      n * (elongated S (rounded n l r) h - elongated S (rounded n l r) 0) +
        (n:ℝ)^2 * (π*(3*h)^2 * (K/(l/4)^2)) := by
  let Q := π*(3*h)^2 * (K/(l/4)^2)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let f := fun k => elongated S (partialBody n k l h r) h - elongated S (partialBody n k l h r) 0
  let d := elongated S (rounded n l r) h - elongated S (rounded n l r) 0
  have hx (k : ℕ) (hk : k ∈ Finset.range n) : f k ≤ d + n * Q :=
    (partial_fee hs he hn hl hr hh hK hp k (Finset.mem_range.mp hk)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hQ))
  rw [average_side_sum hs.translate n hl.le hh.le]
  refine (Finset.sum_le_sum hx).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add,← mul_assoc,sq]

theorem disk_increment (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hn : 2 ≤ n) (hr : 0 < r) (hq : r < q)
    (hl : 0 < side n q r) (hl' : side n q r ≤ r) (hh : 0 < h)
    (hK : 0 ≤ K) (hp : ∀ u > 0, u^2 * TwoSided.pressure S (Step.halfDisk u) 0 ≤ K) :
    let l := side n q r
    average S (rounded n (l+h) r) - average S (rounded n l r) ≤
      n * (Sweep.cost S q h - diskCost S q) +
        (n:ℝ)^2 * (π*(3*h)^2 * (K/(l/4)^2)) :=
  (polygon_increment hs he hn hl hl' hh hK (hp _ (by positivity))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (height hs hn hr hq hh.le)
      (Nat.cast_nonneg _)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
