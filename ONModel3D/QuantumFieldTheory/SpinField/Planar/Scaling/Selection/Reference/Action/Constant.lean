module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Backward

/-! Constant linear test maps and the normalization of a formal prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [DecidableEq ι]

def linear (A : E →ₗ[ℝ] F) : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F where
  toFun x := ofFn fun d => A (term d x)
  map_add' x y := by
    apply ext
    intro d
    simp only [term_ofFn,map_add]
  map_smul' c x := by
    apply ext
    intro d
    simp only [term_ofFn,term_smul,RingHom.id_apply,map_sum,map_smul]

theorem term_linear (A : E →ₗ[ℝ] F) (x : Series ι E) (d : ι →₀ ℕ) :
    term d (linear A x) = A (term d x) := rfl

theorem linear_embed (A : E →ₗ[ℝ] F) (x : E) :
    linear A (embed x : Series ι E) = embed (A x) := by
  apply ext
  intro d
  rw [term_linear,term_embed,term_embed]
  split <;> simp

theorem fixed [Fintype ι] {b : ι → MvPowerSeries ι ℝ} (hb : ∀ i, constantCoeff (b i) = 0)
    {A : (ι →₀ ℕ) → E →ₗ[ℝ] E} {x : E}
    (h : A 0 x = x) (hz : ∀ d, d ≠ 0 → A d x = 0) :
    backward b A (embed x) = embed x := by
  have ha : lift A (embed x) = embed x := by
    apply ext
    intro d
    rw [lift_embed,term_embed]
    split
    · subst d
      exact h
    exact hz d ‹_›
  change change b (lift A (embed x)) = _
  rw [ha,change_embed hb]

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
