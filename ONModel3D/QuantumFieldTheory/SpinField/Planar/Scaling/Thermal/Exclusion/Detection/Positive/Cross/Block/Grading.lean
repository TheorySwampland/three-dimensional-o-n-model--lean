module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Neutral

/-! Complete the nonzero sectors by their common kernel, labelled
zero. Together the projections separate points and sum strongly to
the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter Function
open scoped Classical InnerProductSpace Topology

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure Grading (Γ E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  part : Γ → E →L[ℝ] E
  split : Projections part
  separates : ∀ x, (∀ a, part a x = 0) → x = 0

namespace Grading

variable (g : Grading Γ E)

omit [CompleteSpace E] in
theorem eq {x y : E} (h : ∀ i, g.part i x = g.part i y) : x = y :=
  sub_eq_zero.mp (g.separates _ fun i => by rw [map_sub,h,sub_self])

theorem sum (x : E) : HasSum (fun i => g.part i x) x := by
  have hz := g.separates _ fun i => g.split.vanish i x
  simpa only [hz,sub_zero] using g.split.expand x

end Grading

namespace Projections

variable [Zero Γ] {p : {a : Γ // a ≠ 0} → E →L[ℝ] E} (h : Projections p)

def part (a : Γ) : E →L[ℝ] E := if ha : a = 0 then h.neutral else p ⟨a,ha⟩

theorem zero : h.part 0 = h.neutral := by simp [part]

theorem present {a : Γ} (ha : a ≠ 0) : h.part a = p ⟨a,ha⟩ := by simp [part,ha]

theorem extend : Projections h.part := by
  constructor
  · intro i x y
    by_cases hi : i = 0
    · rw [hi,h.zero,h.neutral_self]
    rw [h.present hi,h.self]
  · intro i x
    by_cases hi : i = 0
    · rw [hi,h.zero,h.neutral_idem]
    rw [h.present hi,h.idem]
  intro i j hij x
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by rwa [← hi,ne_comm]
    rw [hi,h.zero,h.present hj,h.annihilate]
  by_cases hj : j = 0
  · rw [hj,h.zero,h.present hi,h.vanish]
  rw [h.present hi,h.present hj]
  exact h.other _ _ (fun e => hij (congrArg Subtype.val e)) x

def grade : Grading Γ E where
  part := h.part
  split := h.extend
  separates := by
    intro x hx
    have hz := hx 0
    have hp (i) : p i x = 0 := by
      have he := hx i.val
      rwa [h.present i.property] at he
    rwa [h.zero,h.fixed hp] at hz

theorem part_positive {K : Set E} (hc : IsClosed K)
    (hp : ∀ i, ∀ x ∈ K, p i x ∈ K) (hq : ∀ i, ∀ x ∈ K, x - p i x ∈ K)
    (i : Γ) (x : E) (hx : x ∈ K) : h.grade.part i x ∈ K := by
  change h.part i x ∈ K
  by_cases hi : i = 0
  · rw [hi,h.zero]
    exact h.neutral_positive hc hq x hx
  rw [h.present hi]
  exact hp _ _ hx

end Projections
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
