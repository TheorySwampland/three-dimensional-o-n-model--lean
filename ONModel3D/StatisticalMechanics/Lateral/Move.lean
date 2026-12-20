module

public import ONModel3D.StatisticalMechanics.Lateral.Block
public import ONModel3D.StatisticalMechanics.Translation

/-! Moving an insertion window within a section, ising-ii/lateral.md,
lines 16–24 and os/vector/surface.md, lines 78–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism Prism.Spectrum

variable {N : ℕ+} {S B : Finset Site}

def movedTest (x : Site) (a : C(Pattern N S, ℝ)) : C(Pattern N (move x S), ℝ) :=
  ⟨fun p => a (fun i => p (moveIndex x S i)),
    a.continuous.comp (continuous_pi fun i => continuous_apply (moveIndex x S i))⟩

def moved (x : Site) (h : move x S ⊆ B) (a d : C(Pattern N S, ℝ)) (t : ℝ) : Block N B where
  S := move x S
  sub := h
  a := movedTest x a
  d := movedTest x d
  t := t

theorem moved_S (x : Site) (h : move x S ⊆ B) (a d : C(Pattern N S, ℝ)) (t : ℝ) :
    (moved x h a d t).S = move x S := rfl

private theorem movedTest_movePattern (x : Site) (a : C(Pattern N S, ℝ)) (p : Pattern N S) :
    movedTest x a (movePattern N x S p) = a p := by
  simp only [movedTest, ContinuousMap.coe_mk, movePattern_apply]

private theorem kernel_movePattern (x : Site) (β : ℝ) (p q : Pattern N S) :
    kernel N (move x S) β (movePattern N x S p) (movePattern N x S q) = kernel N S β p q := by
  rw [kernel_prod, kernel_prod, ← Equiv.prod_comp (moveIndex x S)]
  simp only [movePattern_apply]

private theorem transform_movedTest (x : Site) (β : ℝ) (a : C(Pattern N S, ℝ))
    (p : Pattern N S) :
    transform N (move x S) β (movedTest x a) (movePattern N x S p) =
      transform N S β a p := by
  rw [transform_apply, transform_apply, ← integral_movePattern x S]
  simp only [movedTest_movePattern, kernel_movePattern]

private theorem form_movedTest (x : Site) (β : ℝ) (a d : C(Pattern N S, ℝ)) :
    form β (movedTest x a) (movedTest x d) = form β a d := by
  rw [form, form, ← integral_movePattern x S]
  simp only [movedTest_movePattern, transform_movedTest]

theorem moved_cost (x : Site) (h : move x S ⊆ B) (a d : C(Pattern N S, ℝ)) (t β : ℝ) :
    (moved x h a d t).cost β = penalty β a d * t^2 := by
  simp only [Block.cost, moved, penalty, form_movedTest]

theorem moved_weight (x : Site) (h : move x S ⊆ B) (a d : C(Pattern N S, ℝ)) (t β : ℝ)
    (k : Fin 3) (s : ℤ) (σ : SpinConfiguration N) :
    (moved x h a d t).weight β (rowAt k B s σ, rowAt k B (s+1) σ) =
      1 + t * readTest k (anti β a d) 0 (shift (x + Pi.single k s) σ) := by
  let τ := shift (x + Pi.single k s) σ
  have hr (u : ℤ) : cut h (rowAt k B (s+u) σ) = movePattern N x S (rowAt k S u τ) := by
    funext j
    obtain ⟨i, rfl⟩ := (moveIndex x S).surjective j
    rw [movePattern_apply]
    change σ ((x + i.val) + Pi.single k (s+u)) =
      σ ((x + Pi.single k s) + (i.val + Pi.single k u))
    rw [Pi.single_add]
    congr 1
    ac_rfl
  have hz := hr 0
  rw [add_zero] at hz
  rw [Block.weight_apply]
  change 1 + t * anti β (movedTest x a) (movedTest x d)
    (cut h (rowAt k B s σ), cut h (rowAt k B (s+1) σ)) =
      1 + t * anti β a d (rowAt k S 0 τ, rowAt k S 1 τ)
  rw [hz, hr 1]
  simp only [anti, ContinuousMap.sub_apply, insertion_apply, transform_movedTest,
    kernel_movePattern]

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
