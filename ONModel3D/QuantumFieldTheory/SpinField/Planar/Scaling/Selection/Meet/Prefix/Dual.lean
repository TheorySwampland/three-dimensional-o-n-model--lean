module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Report

/-! Dual tests of a whole prefix against a fresh local symbol.
The test is evaluated in the two unconditioned experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} (V : Reading T) (p : Law Ω) {i : ℕ}

/-- Move a bounded test of a complete extension to a test of the old
prefix and the local joint reading. -/
def extend (i : ℕ) (φ : T.Key (i+1) → ℝ) (y : T.Key i) (u : V.New i) :=
  if h : ∃ z ∈ T.children i y, V.after i z = u then φ h.choose else 0

theorem bounded (φ : T.Key (i+1) → ℝ) (h : ∀ z ∈ T.keys (i+1), |φ z| ≤ 1)
    (y : T.Key i) (u : V.New i) : |V.extend i φ y u| ≤ 1 := by
  unfold extend
  split
  · next he => exact h _ (mem_filter.mp he.choose_spec.1).1
  · simp

theorem evaluates (hi : i < T.length) (φ : T.Key (i+1) → ℝ)
    {z : T.Key (i+1)} (hz : z ∈ T.keys (i+1)) :
    V.extend i φ (T.prior i z) (V.after i z) = φ z := by
  have hm : z ∈ T.children i (T.prior i z) := mem_filter.mpr ⟨hz,rfl⟩
  have he : ∃ w ∈ T.children i (T.prior i z), V.after i w = V.after i z := ⟨z,hm,rfl⟩
  rw [extend, dite_eq_left he]
  exact congrArg φ (V.distinct i hi _ (T.previous hz) he.choose_spec.1 hm he.choose_spec.2)

/-- Fresh local symbol sampled conditionally on the local prior. -/
def conditional (i : ℕ) (φ : T.Key i → V.New i → ℝ) (y : T.Key i) :=
  ∑ u ∈ values (V.joint i) with V.previous i u = V.before i y,
    (collect (V.joint i) p.prob u / collect (V.old i) p.prob (V.before i y)) * φ y u

theorem children_sum (hi : i < T.length) {y : T.Key i} (hy : y ∈ T.keys i)
    (φ : T.Key (i+1) → ℝ) :
    V.conditional p i (V.extend i φ) y = ∑ z ∈ T.children i y, V.kernel p i z * φ z := by
  symm
  apply sum_bij (fun z _ => V.after i z)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_, (V.consistent i z).trans (congrArg _ h₂)⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h₁
    exact attained (V.joint i) x
  · exact fun _ h₁ _ h₂ => V.distinct i hi y hy h₁ h₂
  · intro u hu
    obtain ⟨z,hz,he⟩ := V.complete i hi y hy u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    exact ⟨z,hz,he⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    rw [← h₂, V.evaluates hi φ h₁, kernel]

theorem original (hi : i < T.length) (φ : T.Key (i+1) → ℝ) :
    ∑ x, p.prob x * V.extend i φ (T.key i x) (V.joint i x) =
      ∑ z ∈ T.keys (i+1), T.prob p (i+1) z * φ z := by
  simp only [Tree.keys, Tree.prob, collect_sum]
  refine sum_congr rfl fun x _ => ?_
  have he := V.evaluates hi φ (T.mem (i+1) x)
  rw [T.forget] at he
  exact congrArg (p.prob x * ·) he

theorem resampled (hi : i < T.length) (φ : T.Key (i+1) → ℝ) :
    ∑ x, p.prob x * V.conditional p i (V.extend i φ) (T.key i x) =
      ∑ z ∈ T.keys (i+1), (T.prob p i (T.prior i z) * V.kernel p i z) * φ z := by
  have hm (z) (hz : z ∈ T.keys (i+1)) : T.prior i z ∈ T.keys i := T.previous hz
  rw [← collect_sum (T.key i) p.prob (V.conditional p i (V.extend i φ)),
    ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun y hy => ?_
  rw [V.children_sum p hi hy, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [(mem_filter.mp hz).2, ← mul_assoc]
  rfl

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
