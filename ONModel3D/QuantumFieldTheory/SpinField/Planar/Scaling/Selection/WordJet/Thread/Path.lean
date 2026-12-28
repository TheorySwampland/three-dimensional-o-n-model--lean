module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Replace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One set of local observations for all retained prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset PowerSeries
open Meet.Sparse
open scoped Classical

/-- Two formal tables over the same sequence of terminal records.
The top box is included as an extension of the empty history. -/
structure Path (H : History) where
  first : H.law.Ω → ℕ → Shift
  second : H.law.Ω → ℕ → Direction
  joint : ∀ i, Local (H.step i).joint
  prior : ∀ i, Local (H.step i).prior
  first_zero : ∀ x ∈ H.law.atoms, first x 0 = 1
  second_zero : ∀ x ∈ H.law.atoms, second x 0 = 1

namespace Path

variable {H : History} (z : Path H) (k m : ℕ) (a : ℝ)

def source (x : H.law.Ω) : Chain Shift where
  full := z.first x
  added i := (z.joint i).source ((H.step i).joint.read x)
  near i := (z.prior i).source ((H.step i).prior.read x)

def target (x : H.law.Ω) : Chain Direction where
  full := z.second x
  added i := (z.joint i).target ((H.step i).joint.read x)
  near i := (z.prior i).target ((H.step i).prior.read x)

def variation : ℝ :=
  ∑ i ∈ range H.length, ((z.joint i).variation k m a + (z.prior i).variation k m a)

def localError (x : H.law.Ω) : ℝ :=
  ((z.target x).weighted (weights H x)).localError (testNorm k a) H.length
    ((z.source x).evaluated m)

theorem local_nonneg (x : H.law.Ω) : 0 ≤ z.localError k m a x := by
  unfold localError Chain.localError
  exact sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

theorem lift {g : Finset H.law.Ω} {τ : ℝ} (hτ : τ ≤ 1/4) (hg : g ⊆ H.good τ) :
    ∑ x ∈ g, (H.law.p x + H.law.q x) * z.localError k m a x ≤ 3 * z.variation k m a := by
  simp only [localError, Chain.localError, variation, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  simp only [mul_add, sum_add_distrib]
  have hgood x (hx : x ∈ g) := (mem_filter.mp (hg hx)).2 i (mem_range.mp hi)
  exact add_le_add ((z.joint i).lift k m a hτ (hg.trans (H.subset _)) (fun x hx => (hgood x hx).1))
    ((z.prior i).lift k m a hτ (hg.trans (H.subset _)) (fun x hx => (hgood x hx).2))

end Path
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
