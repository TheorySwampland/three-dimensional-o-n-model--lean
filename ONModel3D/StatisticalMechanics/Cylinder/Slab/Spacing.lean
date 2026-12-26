module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Gaps
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Center
import Mathlib.Tactic

/-! Allocate powers on both sides of every insertion after the diagonal
perturbations. The final gap closes the period exactly, also when the
two batches cross the chosen origin in the periodic square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Diagonal (level span)

variable {p : ℕ} {rev : Bool} {s : Label a → Diagonal.Site L} {K : Label a → ℕ}

theorem lifted (ha : 0 < a) (hd : 16 * a * d ≤ L.val) (hp : 6*p + 10*k ≤ d)
    (hs : Near rev k d s) (hK : ∀ i, K i ≤ k) :
    ∃ t : ℕ → ℤ, t (4*a) = t 0 + L.val ∧
      (∀ i : Fin (4*a), (↑(6*p + 2*K (enumeration rev a i)) : ℤ) ≤
        t (i.val+1) - t i.val) ∧
      ∀ i : Fin (4*a), level rev (s (enumeration rev a i)) = (t i.val : ZMod L.val) := by
  choose z hz using hs
  let e := enumeration rev a
  let f (j : ℕ) := z (e (if h : j < 4*a then ⟨j,h⟩ else ⟨0,by omega⟩))
  have hf (j : ℕ) : |f j| ≤ 4*(k:ℤ) := (hz _).1
  let t (j : ℕ) := center L rev a k d j + f j
  refine ⟨t, ?_, fun i => ?_, fun i => ?_⟩
  · have he : f (4*a) = f 0 := by simp [f, show 0 < 4*a by omega]
    unfold t
    rw [center_wrap L rev ha k d, he]
    omega
  · have hc := center_next L rev ha hd (by omega : 10*k ≤ d) i.val
    have hi := hK (enumeration rev a i)
    have hf₁ := abs_le.mp (hf i.val)
    have hf₂ := abs_le.mp (hf (i.val+1))
    unfold t
    omega
  · have hc := center_number L rev k d (enumeration rev a i)
    rw [number_enumeration] at hc
    have hi : f i.val = z (enumeration rev a i) := by simp [f,e,i.isLt]
    rw [(hz _).2]
    unfold t
    rw [hi, hc]
    simp only [Int.cast_add, apply_ite (Int.cast : ℤ → ZMod L.val), Int.cast_natCast,
      Int.cast_zero, Int.cast_neg]

theorem spacing (ha : 0 < a) (hd : 16 * a * d ≤ L.val) (hp : 6*p + 10*k ≤ d)
    (hs : Near rev k d s) (hK : ∀ i, K i ≤ k) :
    ∃ e : Fin (4*a) ≃ Label a, ∃ b : ZMod L.val, ∃ q : Fin (4*a) → ℕ,
      (∀ i, 2*p ≤ q i) ∧
      (∑ i, span p (K (e i)) (q i)) = L.val ∧
      ∀ i, level rev (s (e i)) = b +
        ↑(∑ l ∈ Finset.Iio i, span p (K (e l)) (q l)) + ↑(2*p) := by
  obtain ⟨t,ht,hu,he⟩ := lifted ha hd hp hs hK
  obtain ⟨q,hq,hlen,hpos⟩ := gaps (fun i => K (enumeration rev a i)) t L ht hu
  refine ⟨enumeration rev a, (t 0 : ZMod L.val) - ↑(2*p), q, hq, hlen, fun i => ?_⟩
  have hi := congrArg (fun z : ℤ => (z : ZMod L.val)) (hpos i)
  simp only [Int.cast_natCast, Int.cast_sub] at hi
  rw [he i, hi]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
