module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Split

/-! Condition a finite product of spin measures on the fixed sites of
an involution. The two open sides are parametrized by the same index
type, with no duplicated integration over the fixed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {N : ℕ+} {T I : Type}

/-- Average first over the embedded coordinates and then over the rest. -/
theorem integral_nonneg_of_overwrite [Fintype I] [Fintype T] (j : I ↪ T)
    {F : (T → Spin N) → ℝ} (hi : Integrable F (spinProduct N T))
    (h : ∀ σ, 0 ≤ ∫ η, F (overwrite j σ η) ∂spinProduct N I) :
    0 ≤ ∫ σ, F σ ∂spinProduct N T := by
  let J := {t : T // t ∉ Set.range j}
  let e : I ⊕ J ≃ T :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have he (η : I → Spin N) (ζ : J → Spin N) :
      joinSpins N e (η,ζ) = overwrite j (joinSpins N e (fun _ => s,ζ)) η := by
    funext t
    obtain ⟨i|k,rfl⟩ := e.surjective t
    · rw [joinSpins_left, show e (.inl i) = j i from rfl, overwrite_at]
    · have hn : e (.inr k) ∉ Set.range j := k.property
      rw [overwrite_outside j _ _ hn, joinSpins_right, joinSpins_right]
  rw [integral_joinSpins e hi]
  apply integral_nonneg
  intro ζ
  change 0 ≤ ∫ η, F (joinSpins N e (η,ζ)) ∂spinProduct N I
  rw [show (fun η => F (joinSpins N e (η,ζ))) =
      (fun η => F (overwrite j (joinSpins N e (fun _ => s,ζ)) η)) by
    funext η
    exact congrArg F (he η ζ)]
  exact h _

/-- The points outside the two open halves are fixed individually. -/
structure Mirror (T : Type) where
  flip : T → T
  twice : Function.Involutive flip
  side : Set T
  disjoint : ∀ x ∈ side, flip x ∉ side
  fixed : ∀ x, x ∉ side → flip x ∉ side → flip x = x

namespace Mirror

variable (m : Mirror T)

def embedding : (↥m.side ⊕ ↥m.side) ↪ T where
  toFun := Sum.elim Subtype.val (fun x => m.flip x.val)
  inj' := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · change x.val = m.flip y.val at he
      exact False.elim (m.disjoint _ y.property (he ▸ x.property))
    · change m.flip x.val = y.val at he
      exact False.elim (m.disjoint _ x.property (he.symm ▸ y.property))
    · exact congrArg Sum.inr (Subtype.ext (m.twice.injective he))

/-- The outside configuration supplies just the fixed spins. -/
def stitch (σ : T → Spin N) (η ζ : ↥m.side → Spin N) : T → Spin N :=
  overwrite m.embedding σ (Sum.elim η ζ)

theorem stitch_pos (σ : T → Spin N) (η ζ : ↥m.side → Spin N) {x : T} (hx : x ∈ m.side) :
    m.stitch σ η ζ x = η ⟨x,hx⟩ :=
  overwrite_at m.embedding σ (Sum.elim η ζ) (.inl ⟨x,hx⟩)

theorem stitch_neg (σ : T → Spin N) (η ζ : ↥m.side → Spin N) {x : T}
    (hx : m.flip x ∈ m.side) : m.stitch σ η ζ x = ζ ⟨m.flip x,hx⟩ := by
  have he := overwrite_at m.embedding σ (Sum.elim η ζ) (.inr ⟨m.flip x,hx⟩)
  change m.stitch σ η ζ (m.flip (m.flip x)) = _ at he
  rw [m.twice x] at he
  exact he

theorem stitch_wall (σ : T → Spin N) (η ζ : ↥m.side → Spin N) {x : T}
    (hx : x ∉ m.side) (hy : m.flip x ∉ m.side) : m.stitch σ η ζ x = σ x := by
  apply overwrite_outside
  rintro ⟨y|y,he⟩
  · exact hx (he ▸ y.property)
  · change m.flip y.val = x at he
    exact hy ((congrArg m.flip he).symm.trans (m.twice _) ▸ y.property)

theorem stitch_flip (σ : T → Spin N) (η ζ : ↥m.side → Spin N) :
    m.stitch σ η ζ ∘ m.flip = m.stitch σ ζ η := by
  funext x
  rw [Function.comp_apply]
  by_cases hx : x ∈ m.side
  · have hy : m.flip (m.flip x) ∈ m.side := by rwa [m.twice]
    rw [m.stitch_neg _ _ _ hy, m.stitch_pos _ _ _ hx]
    exact congrArg ζ (Subtype.ext (m.twice x))
  by_cases hy : m.flip x ∈ m.side
  · rw [m.stitch_pos _ _ _ hy, m.stitch_neg _ _ _ hy]
  · rw [m.fixed x hx hy, m.stitch_wall _ _ _ hx hy, m.stitch_wall _ _ _ hx hy]

theorem stitch_left (σ : T → Spin N) (η ζ τ : ↥m.side → Spin N) {x : T}
    (hx : m.flip x ∉ m.side) : m.stitch σ η ζ x = m.stitch σ η τ x := by
  by_cases h : x ∈ m.side
  · rw [m.stitch_pos _ _ _ h, m.stitch_pos _ _ _ h]
  · rw [m.stitch_wall _ _ _ h hx, m.stitch_wall _ _ _ h hx]

theorem stitch_right (σ : T → Spin N) (η ζ τ : ↥m.side → Spin N) {x : T}
    (hx : x ∉ m.side) : m.stitch σ η ζ x = m.stitch σ τ ζ x := by
  by_cases h : m.flip x ∈ m.side
  · rw [m.stitch_neg _ _ _ h, m.stitch_neg _ _ _ h]
  · rw [m.stitch_wall _ _ _ hx h, m.stitch_wall _ _ _ hx h]

theorem continuous_overwrite (σ : T → Spin N) : Continuous (overwrite m.embedding σ) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ Set.range m.embedding
  · obtain ⟨z,rfl⟩ := hx
    simp only [overwrite_at]
    exact continuous_apply _
  · simp only [overwrite_outside _ _ _ hx]
    exact continuous_const

/-- A square factorization on each pair of reflected halves proves
positivity before integrating over the fixed spin values. -/
theorem integral_nonneg_of_square [Fintype T] {F : (T → Spin N) → ℝ}
    (hc : Continuous F)
    (hs : ∀ σ, ∃ G : (↥m.side → Spin N) → ℝ, ∀ η ζ,
      F (m.stitch σ η ζ) = G η * G ζ) :
    0 ≤ ∫ ω, F ω ∂spinProduct N T := by
  apply integral_nonneg_of_overwrite m.embedding
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  intro σ
  obtain ⟨G,hG⟩ := hs σ
  have hi : Integrable (F ∘ overwrite m.embedding σ)
      (spinProduct N (↥m.side ⊕ ↥m.side)) :=
    (hc.comp (m.continuous_overwrite σ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (η ζ : ↥m.side → Spin N) :
      joinSpins N (Equiv.refl _) (η,ζ) = Sum.elim η ζ := by
    funext x
    cases x with
    | inl i => exact joinSpins_left (Equiv.refl _) η ζ i
    | inr i => exact joinSpins_right (Equiv.refl _) η ζ i
  rw [show (fun η => F (overwrite m.embedding σ η)) = F ∘ overwrite m.embedding σ from rfl,
    integral_joinSpins (Equiv.refl _) hi]
  unfold stitch at hG
  simp only [Function.comp_apply, hj, hG, integral_mul_const, integral_const_mul]
  exact mul_self_nonneg _

end Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
