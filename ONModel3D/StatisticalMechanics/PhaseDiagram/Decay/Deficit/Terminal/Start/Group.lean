module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Matrix

/-! The shape comparison on a group of initial positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

open Finset MeasureTheory Ladder.Walk

open scoped Classical

variable {N : ℕ+} {S : Finset Site} {r R L : ℕ} {A : ℝ} {p : ℤ}
    {e : Fin r} {I : Set ↥S} {μ : Measure (SpinConfiguration N)}
    {Q : ↥S → SpinConfiguration N → ℝ} {E : (SpinConfiguration N → ℝ) → ℝ}

abbrev Positions (e : Fin r) (I : Set ↥S) := {x : Fin r → ↥S // x e ∈ I}

/-- The table with its original shape weight, before grouping the slots
by their minimum. -/
def table (A : ℝ) (L R : ℕ) (Q : ↥S → SpinConfiguration N → ℝ)
    (E : (SpinConfiguration N → ℝ) → ℝ) (e : Fin r) (I : Set ↥S)
    (x : Positions e I) (σ : SpinConfiguration N) : ℝ :=
  Real.sqrt (shape A L R x.val) * Tensor.third E Q x.val σ

theorem table_tame (hQ : ∀ y, Tame μ (Q y)) (x : Positions e I) :
    Tame μ (table A L R Q E e I x) :=
  (Tame.const _).mul (tame_third hQ E x.val)

theorem lift_injective : Function.Injective (fun x : Positions e I => Cap.lift x.val) :=
  fun _ _ h => Subtype.ext (funext fun i => congrFun h ⟨i,mem_univ _⟩)

/-- On the chosen group the mask is one. The change from the fixed-base
height to the true shape is a diagonal contraction. -/
theorem entry (L : ℕ) (Q : ↥S → SpinConfiguration N → ℝ) (E : (SpinConfiguration N → ℝ) → ℝ)
    {x : Positions e I} (hg : Group A R p x.val) (σ : SpinConfiguration N) :
    table A L R Q E e I x σ =
      (Real.sqrt (shape A L R x.val) / Cap.height A L R r p (Cap.lift x.val)) *
        Cap.table A L R p Q E (Cap.slots A R p e I) univ (Cap.lift x.val) σ := by
  have hm : Cap.mask (Cap.slots A R p e I) univ (Cap.lift x.val) = 1 := by
    unfold Cap.mask
    refine ite_eq_left fun a => ⟨hg.1 a, fun hr => hg.2.1 hr a, ?_⟩
    intro ha
    rw [Cap.lift, ha]
    exact x.property
  have he : Tensor.third E Q (Cap.lift x.val) = Tensor.third E Q x.val := by
    rw [Table.Partition.third_eq, Table.Partition.third_eq]
    exact Table.Partition.removed_equiv _ _ _ (Equiv.subtypeUnivEquiv mem_univ) _
  rw [table, Cap.table, hm, he, mul_one, ← mul_assoc,
    div_mul_cancel₀ _ (Cap.height_pos _ _ _ _ _ _).ne']

theorem entry_le (L : ℕ) {x : Positions e I} (hg : Group A R p x.val) :
    |Real.sqrt (shape A L R x.val) / Cap.height A L R r p (Cap.lift x.val)| ≤ 1 := by
  have hp := Cap.height_pos A L R r p (Cap.lift x.val)
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le), div_le_one hp]
  exact Cap.height_group hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
end
