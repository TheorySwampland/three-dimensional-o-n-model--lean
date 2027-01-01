module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine propagation of the exterior projections, convergence to a constant at the last visit and the finite reverse comparison of the original test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)

variable {Ω X Y Z : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, Fintype (X i)] {n d k : ℕ}
    {E M N B H L P δ : ℝ}
    {q : ∀ i, Law (X i)} {p : ∀ i, Law (Ω i)} {V : ∀ i, Ω i → Direction}
    {a : ∀ i, Ω i → X i} {b : ∀ i, Ω i → X (i+1)} {c : ∀ i, Ω i → Y i}
    {e : ∀ i, X i → Z i} {A G W U : ∀ i, X i → Direction}

def bill (k n : ℕ) (E M N B H L P : ℝ) :=
  n * L + P * (2*B + (n * E * (1 + 2*M*M*n)^k + H*B*N))

def reading {X : Type} [Fintype X] (q : Law X) (U G : X → Direction) :=
  average univ q.mass fun x => U x * G x

theorem terminal_walk (hE : 0 ≤ E) (hB : 0 < B)
    (hz : ∀ x, A 0 x = 0)
    (ha : ∀ i < n, ∀ g, (p i).mean (g ∘ a i) = (q i).mean g)
    (hb : ∀ i < n, ∀ g, (p i).mean (g ∘ b i) = (q (i+1)).mean g)
    (hV : ∀ i < n, Controlled (p i) (c i) (V i) k 2 M)
    (he : ∀ i < n, ∀ j ≤ k, BoundedJet (p i) j (order k 2 j) E
      (fun x => A (i+1) (b i x) -
        conditional (p i).mass (c i) (V i) (A i ∘ a i) x))
    (ht : A n = conditional (q n).mass (e n) (W n) (G n))
    (hw : ∀ x, constantCoeff (W n x) = 1)
    (hm : BoundedJet (q n) k 8 H (W n))
    (hn : BoundedJet (q n) k 4 N (fun x => (project univ (q n).mass (e n) (W n) x)⁻¹))
    {v : Direction} (hf : BoundedJet (q n) k 8 B (fun x => G n x - v))
    (hp : BoundedJet (q n) k 2 P (U n))
    (hd : d ≤ k)
    (hl : ∀ i < n, |coeff d (reading (q (i+1)) (U (i+1)) (G (i+1))) -
      coeff d (reading (q i) (U i) (G i))| ≤ L) :
    |coeff d (reading (q 0) (U 0) (G 0))| ≤ bill k n E M N B H L P := by
  have hr := recurrence (r := 2) (by decide) hE hz ha hb hV he (le_refl k) (le_refl n)
  rw [ht,show order k 2 k = 2 by simp [order]] at hr
  have hx := terminal_value hd hB hw hm hn hr hf hp
  let u := fun i => coeff d (reading (q i) (U i) (G i))
  have hs : |u 0-u n| ≤ n * L := by
    rw [abs_sub_comm,← sum_range_sub u]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range,nsmul_eq_mul] using
      (sum_le_card_nsmul (range n) (fun i => |u (i+1)-u i|) L
        (fun i hi => hl i (mem_range.mp hi)))
  change |u 0| ≤ _
  have heq : |u 0| ≤ |u 0-u n|+|u n| := by
    simpa only [sub_zero] using abs_sub_le (u 0) (u n) (0:ℝ)
  exact heq.trans (add_le_add hs hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
