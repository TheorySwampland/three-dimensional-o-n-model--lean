module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.System

/-! Ordinary continuity of each mixed root reading suffices to remove the formal conditioning defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Filter Meet.Coupling
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ} {u f : E →L[ℝ] ℝ} {e : E}
    {T : E →ₗ[ℝ] E}

open MvPowerSeries Series

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : (ι →₀ ℕ) → Module.End ℝ E} {Γ : Site → (ι →₀ ℕ) → Module.End ℝ E}
    {parent : Site → Site} {F b : ι → MvPowerSeries ι ℝ}
    {L : (ι →₀ ℕ) → E →L[ℝ] ℝ}

def evaluate (L : (ι →₀ ℕ) → E →L[ℝ] ℝ) :
    Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ :=
  value (fun d => (L d).toLinearMap)

omit [Fintype ι] in
theorem evaluate_embed (L : (ι →₀ ℕ) → E →L[ℝ] ℝ) (x : E) (d : ι →₀ ℕ) :
    coeff d (evaluate L (embed x)) = L d x :=
  value_embed _ _ _

omit [Fintype ι] in
theorem defect {T' : (ι →₀ ℕ) → Module.End ℝ E}
    (hc : ∀ i j, Continuous fun x => L i (T' j x))
    (h₀ : T' 0 e = e) (h₁ : ∀ d, d ≠ 0 → T' d e = 0) (d : ι →₀ ℕ) :
    ∃ f : E →L[ℝ] ℝ, f e = 0 ∧ ∀ x, f x =
      coeff d (evaluate L (embed x) - evaluate L (lift T' (embed x))) := by
  let B (a : (ι →₀ ℕ) × (ι →₀ ℕ)) : E →L[ℝ] ℝ :=
    ⟨(L a.1).toLinearMap.comp (T' a.2),hc a.1 a.2⟩
  let f := L d - ∑ a ∈ Finset.antidiagonal d, B a
  have hf (x) : f x = coeff d (evaluate L (embed x) - evaluate L (lift T' (embed x))) := by
    rw [map_sub,evaluate_embed]
    unfold f evaluate
    simp only [_root_.sub_apply,_root_.sum_apply,value_coeff,lift_embed]
    rfl
  refine ⟨f,?_,hf⟩
  have he : lift T' (embed e) = embed e := by
    apply Series.ext
    intro n
    rw [lift_embed,term_embed]
    split
    · subst n
      exact h₀
    exact h₁ n ‹_›
  rw [hf,he,sub_self,map_zero]

theorem Conditioning.decays (h : Conditioning b A Γ parent)
    (ha : ∀ i, constantCoeff (Letter.step F i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst (Letter.step F) (b i) = X i)
    (he : ∀ x, evaluate L (embed x) =
      subst (Letter.step F) (evaluate L (backward b A (embed x))))
    (hc : ‖C.comp (remove (ContinuousLinearMap.apply ℝ ℝ e) u)‖ < 1)
    (ht : ∀ d x, C d x = d (A 0 x)) (hu : A 0 e = e)
    (hΓ : ∀ i j, Continuous fun x => L i (Γ 0 j x))
    (h₀ : Γ 0 0 e = e) (h₁ : ∀ d, d ≠ 0 → Γ 0 d e = 0) :
    (h.system ha hb hab he).Decays := by
  intro d x
  obtain ⟨f,hf,hv⟩ := defect hΓ h₀ h₁ d
  refine (decay hc ht hu hf x).congr fun n => ?_
  exact hv _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
