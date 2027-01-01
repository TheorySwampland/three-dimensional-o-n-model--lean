module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Price
import Mathlib.Tactic.Ring

/-! Allow every unit direction in the sampling estimate, including a
common contraction of all interpolation nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Filter Finset Reference Meet Meet.Reading
open Ancestor.Shift.Scale (Rapid radius)
open Ancestor.Coordinate (curve)
open Window (evaluate)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Detector A X} {S R j : ℕ → ℕ}
    {F : Jet.Laws A X S} {a y : ℕ → ℝ} {l : Filter ℕ} {k n d : ℕ}

def Sample (D : Detector A X) (R : ℕ → ℕ) (F : Jet.Laws A X S) (k n : ℕ)
    (b : ℝ) (s M : ℕ) (x : X) : Prop :=
  ∀ z : X, ∀ t : ℝ, b^16 • x = t • z →
    ∀ m ≤ M, ∀ f : Reverse.Test A m, (∀ u, |f u| ≤ 1) →
      |readout k (evaluate m f) (following R F s) (t • z) -
        readout k (evaluate m f) (measured_rows (Jet.row R F) (s+1)).terms
          (curve k (axis D R F s) z t)| ≤ b^n

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem uniform {P : ℕ → X → Prop}
    (h : ∀ x : ℕ → X, (∀ᶠ s in l, ‖x s‖ ≤ 1) → ∀ᶠ s in l, P s (x s)) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → P s x := by
  let bad (s : ℕ) (x : X) := ‖x‖ ≤ 1 ∧ ¬ P s x
  let v (s : ℕ) := if e : ∃ x, bad s x then e.choose else 0
  have hv (s : ℕ) (e : ∃ x, bad s x) : bad s (v s) := by
    rw [show v s = e.choose from dite_eq_left e]
    exact e.choose_spec
  have hu (s : ℕ) : ‖v s‖ ≤ 1 := by
    by_cases e : ∃ x, bad s x
    · exact (hv s e).1
    rw [show v s = 0 from dite_eq_right e,norm_zero]
    exact zero_le_one
  filter_upwards [h v (.of_forall hu)] with s hs x hx
  exact Classical.byContradiction fun hn => (hv s ⟨x,hx,hn⟩).2 hs

theorem from_sample {s M : ℕ} {b ε : ℝ} (hb : 0 < b) (hd : 0 < d) (hk : d ≤ k)
    (hs : ∀ x : X, ‖x‖ ≤ 1 → Sample D R F k n b s M x)
    (he : price k d * b^n ≤ (b^16*unit k)^d * ε)
    (x : X) (hx : ‖x‖ ≤ 1) (m : ℕ) (hm : m ≤ M)
    (f : Reverse.Test A m) (hf : ∀ u, |f u| ≤ 1) :
    |evaluate m f (following R F s d (fun _ => x)) -
      evaluate m f (again D R F s d (fun _ => x))| ≤ ε := by
  have hu := mul_pos (pow_pos hb 16) (unit_pos k)
  apply le_of_mul_le_mul_left _ (pow_pos hu d)
  refine le_trans (estimate hd hk hu (evaluate m f) (following R F s)
    (measured_rows (Jet.row R F) (s+1)).terms (axis D R F s) x ?_) he
  intro i hi
  exact hs _ (node hx hi) x _ (by rw [smul_smul,mul_assoc]) m hm f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end
