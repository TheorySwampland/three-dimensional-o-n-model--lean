module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Threshold

/-! Combining simultaneous threshold tests on one stopped law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Threshold

open Report


variable {K : ℕ} {ι κ : Type} (U : Threshold ι K) (V : Threshold κ K) (T : Schatten.Tree (Record K))
  (B ε : ℝ)

/-- The improvement required at a particular provisional constant. -/
def Better (W : Threshold ι K) (T : Schatten.Tree (Record K)) (B ε : ℝ) : Prop :=
  ∀ i, T.moment (W.order i) (W.X i) ≤ ε * B ^ (W.degree i) * W.scale i

/-- Put two lists of thresholds together, keeping each individual order. -/
def mix : Threshold (ι ⊕ κ) K where
  X := Sum.elim U.X V.X
  order := Sum.elim U.order V.order
  degree := Sum.elim U.degree V.degree
  scale := Sum.elim U.scale V.scale
  level := Sum.elim U.level V.level
  nonneg := fun i => Sum.rec U.nonneg V.nonneg i
  positive := fun i => Sum.rec U.positive V.positive i
  degree_ne := fun i => Sum.rec U.degree_ne V.degree_ne i
  scale_pos := fun i => Sum.rec U.scale_pos V.scale_pos i
  level_pos := fun i => Sum.rec U.level_pos V.level_pos i

theorem cost_mix [Fintype ι] [Fintype κ] : (U.mix V).cost ε = U.cost ε + V.cost ε := by
  rw [cost,Fintype.sum_sum_type]
  rfl

theorem bounded_mix : (U.mix V).Bounded T B ↔ U.Bounded T B ∧ V.Bounded T B :=
  ⟨fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩,
    fun h i => Sum.rec h.1 h.2 i⟩

theorem better_mix : (U.mix V).Better T B ε ↔ U.Better T B ε ∧ V.Better T B ε :=
  ⟨fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩,
    fun h i => Sum.rec h.1 h.2 i⟩

theorem reach_mix (ξ : Record K) : (∃ i, (U.mix V).level i ≤ (U.mix V).X i ξ) ↔
    (∃ i, U.level i ≤ U.X i ξ) ∨ (∃ j, V.level j ≤ V.X j ξ) := by
  constructor
  · rintro ⟨i | j,h⟩
    exacts [.inl ⟨i,h⟩,.inr ⟨j,h⟩]
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    exacts [⟨.inl i,h⟩,⟨.inr j,h⟩]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Threshold
end
