module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Move
import Mathlib.Tactic.FunProp

/-! With no coordinate ties, two nested suffix translations change a
single coordinate of a single label. Each intermediate configuration
depends continuously on the target and fixes the starting point, so the
required gaps persist for nearby targets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation Filter
open scoped Topology

variable {n : ℕ} {P : Config 2 n → Prop}

private def patch (x : Config 2 n) (S : Finset (Fin n × Fin 3)) (y : Config 2 n) : Config 2 n :=
  fun i j => if (i, j) ∈ S then y i j else x i j

private theorem continuous_patch (x : Config 2 n) (S : Finset (Fin n × Fin 3)) :
    Continuous (patch x S) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : (i, j) ∈ S <;> simp only [patch, h, ite_true, ite_false] <;> fun_prop

private theorem tendsto_patch (x : Config 2 n) (S : Finset (Fin n × Fin 3)) :
    Tendsto (patch x S) (𝓝 x) (𝓝 x) := by
  have he : patch x S x = x := by ext; simp [patch]
  simpa only [he] using (continuous_patch x S).tendsto x

private theorem GapInvariant.patch_insert (hp : GapInvariant P) (x : Config 2 n) (hx : Untied x)
    (S : Finset (Fin n × Fin 3)) (i : Fin n) (j : Fin 3) :
    ∀ᶠ y in 𝓝 x, P (patch x S y) ↔ P (patch x (insert (i,j) S) y) := by
  let A := Finset.univ.filter fun k => x i j ≤ x k j
  let B := Finset.univ.filter fun k => x i j < x k j
  have ha : gap (.axis j) A x := by
    intro k hk l hl
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    exact lt_of_lt_of_le (lt_of_not_ge hk) hl
  have hb : gap (.axis j) B x := by
    intro k hk l hl
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    exact lt_of_le_of_lt (le_of_not_gt hk) hl
  let t (y : Config 2 n) := y i j - patch x S y i j
  let u (y : Config 2 n) := move (.axis j) A (t y) (patch x S y)
  have ht : Continuous t :=
    ((continuous_apply j).comp (continuous_apply i)).sub
      ((continuous_apply j).comp ((continuous_apply i).comp (continuous_patch x S)))
  have hu : Continuous u := by
    have hc := continuous_patch x S
    apply continuous_pi
    intro k
    by_cases h : k ∈ A <;> simp only [u, move, h, ite_true, ite_false] <;> fun_prop
  have hx' : u x = x := by
    have he : patch x S x = x := by ext; simp [patch]
    simp only [u, t, he, sub_self, move_zero]
  have hlim : Tendsto u (𝓝 x) (𝓝 x) := by simpa only [hx'] using hu.tendsto x
  have he (y : Config 2 n) : move (.axis j) B (-(t y)) (u y) =
      patch x (insert (i,j) S) y := by
    funext k l
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l
        simp [u, t, move, Normal.vector, A, B, patch]
      · simp [u, move, Normal.vector, A, B, patch, hl]
    have hiff : k ∈ A ↔ k ∈ B := by
      have hne : x i j ≠ x k j := fun he => hk ((hx j he).symm)
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne h hne, fun h => h.le⟩
    by_cases h : k ∈ B <;> simp [u, move, hiff, h, patch, hk]
  filter_upwards [(tendsto_patch x S).eventually (gap_near ha),
    hlim.eventually (gap_near ha), hlim.eventually (gap_near hb),
    (tendsto_patch x (insert (i,j) S)).eventually (gap_near hb)] with y h₁ h₂ h₃ h₄
  rw [← he y] at h₄ ⊢
  exact (hp _ _ (t y) _ h₁ h₂).trans (hp _ _ (-(t y)) _ h₃ h₄)

theorem GapInvariant.constantNear_of_untied (hp : GapInvariant P) (x : Config 2 n)
    (hx : Untied x) : ConstantNear P x := by
  have h (S : Finset (Fin n × Fin 3)) : ∀ᶠ y in 𝓝 x, P (patch x S y) ↔ P x := by
    induction S using Finset.induction_on with
    | empty =>
      refine Eventually.of_forall fun y => ?_
      rw [show patch x ∅ y = x by ext; simp [patch]]
    | @insert a S _ ih =>
      obtain ⟨i, j⟩ := a
      filter_upwards [ih, hp.patch_insert x hx S i j] with y hy he
      exact he.symm.trans hy
  have he (y : Config 2 n) : patch x Finset.univ y = y := by ext; simp [patch]
  simpa only [ConstantNear, he] using h Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
