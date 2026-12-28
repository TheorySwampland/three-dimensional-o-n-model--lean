module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Dual

/-! A test against an independent local draw controls each change of
conditional expectation, under its own true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {V : Reading T} {p q : Law Ω} {ε : ℝ}

/-- Conditional separation under the *one true law*. The fresh
symbol on the right is sampled given the local portion of the prefix.
The bound is tested on functions of both sides of the separation. -/
def Separated (V : Reading T) (p : Law Ω) (ε : ℝ) : Prop :=
  ∀ i < T.length, ∀ φ : T.Key i → V.New i → ℝ, (∀ y u, |φ y u| ≤ 1) →
    |(∑ x, p.prob x * φ (T.key i x) (V.joint i x)) -
      (∑ x, p.prob x * V.conditional p i φ (T.key i x))| ≤ ε

theorem Separated.bound (h : V.Separated p ε) {i : ℕ} (hi : i < T.length) :
    ∑ z ∈ T.keys (i+1), |T.defect p (V.kernel p) i z| ≤ ε := by
  let f := T.defect p (V.kernel p) i
  let φ (z) := if 0 ≤ f z then (1:ℝ) else -1
  have hb (z) (_ : z ∈ T.keys (i+1)) : |φ z| ≤ 1 := by unfold φ; split <;> simp
  have he := h i hi (V.extend i φ) (V.bounded φ hb)
  rw [V.original p hi, V.resampled p hi, ← sum_sub_distrib] at he
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans he)
  refine sum_congr rfl fun z _ => ?_
  rw [← sub_mul]
  change |f z| = f z * φ z
  unfold φ
  split
  · next hs => rw [abs_of_nonneg hs,mul_one]
  · next hs => rw [abs_of_neg (lt_of_not_ge hs),mul_neg_one]

/-- Derive the full replacement estimate from the two exact finite
laws. No variation hypotheses on the partially changed paths are used. -/
theorem shield (hp : V.Supported p) (hq : V.Supported q)
    (hl : V.Separated p ε) (hr : V.Separated q ε) :
    (V.history p q).Shield ε := by
  intro i hi
  change i < T.length at hi
  change Switch univ (T.edge p) (fun j => (V.transition p q j).left) T.length i ε ∧
    Switch univ (T.edge q) (fun j => (V.transition p q j).right) T.length i ε
  rw [V.left,V.right]
  exact ⟨(V.rows p hp).switch p hi (hl.bound hi), (V.rows q hq).switch q hi (hr.bound hi)⟩

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
