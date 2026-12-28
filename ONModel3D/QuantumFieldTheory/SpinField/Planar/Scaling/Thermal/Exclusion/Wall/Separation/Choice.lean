module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Table

/-! Convert finitely many angular scores into one measurable charge.
An error estimate for a single level uses the total deviation of
the scores and the maximum of their magnetic counterparts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory
open scoped Classical

variable {Γ : Type*} {s : Finset Γ} {k : Γ} {B : Set Site} {Y X : Γ → Reading}
  {L : Spin → Γ} {M : Reading}

theorem winner [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (hs : s.Nonempty) (hy : ∀ k, Valid (Y k)) (hd : ∀ k, DependsOn (Y k) B) :
    ∃ L : Spin → Γ, Measurable L ∧ DependsOn L B ∧
      ∀ σ, L σ ∈ s ∧ ∀ k ∈ s, Y k σ ≤ Y (L σ) σ := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert k s _ ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨L,hL,hB,ht⟩ := ih hn
      have hm : Measurable (fun p : Γ × Spin => Y p.1 p.2) :=
        measurable_from_prod_countable_right fun k => (hy k).1
      let U := fun σ => if Y (L σ) σ ≤ Y k σ then k else L σ
      refine ⟨U,Measurable.ite (measurableSet_le (hm.comp (hL.prodMk measurable_id))
        (hy k).1) measurable_const hL,?_,?_⟩
      · intro σ τ he
        unfold U
        rw [hB he,hd k he,hd (L τ) he]
      intro σ
      obtain ⟨h₁,h₂⟩ := ht σ
      unfold U
      split
      · rename_i h
        refine ⟨Finset.mem_insert_self ..,fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        exact (h₂ a ha).trans h
      · rename_i h
        refine ⟨Finset.mem_insert_of_mem h₁,fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_of_not_ge h
        exact h₂ a ha
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => k,measurable_const,fun _ _ _ => rfl,fun _ => by simp⟩

private theorem loss_at {x y : Γ → ℝ} {a b : Γ} (hk : k ∈ s)
    (hx : ∀ g, x g ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ s) (hb : b ∈ s) (h : y b ≤ y a) :
    |(if a = k then (1:ℝ) else 0) - x k| ≤
      1 + (∑ g ∈ s, x g) - 2 * x b + 4 * ∑ g ∈ s, |x g - y g| := by
  have h₁ (g) (hg : g ∈ s) : |x g - y g| ≤ ∑ u ∈ s, |x u - y u| :=
    Finset.single_le_sum (f := fun u => |x u - y u|) (fun _ _ => abs_nonneg _) hg
  have h₂ : x b ≤ x a + 2 * ∑ g ∈ s, |x g - y g| := by
    linarith only [h,(le_abs_self _).trans (h₁ b hb),(neg_le_abs _).trans (h₁ a ha)]
  have h₃ := Finset.single_le_sum (f := x) (fun g _ => (hx g).1) ha
  split
  · rename_i he
    subst k
    rw [abs_of_nonneg (sub_nonneg.mpr (hx a).2)]
    linarith only [h₂,h₃]
  · rename_i he
    rw [zero_sub,abs_neg,abs_of_nonneg (hx k).1]
    have h₄ : x k ≤ ∑ g ∈ s.erase a, x g :=
      Finset.single_le_sum (f := x) (fun g _ => (hx g).1) (Finset.mem_erase.mpr ⟨Ne.symm he,hk⟩)
    linarith only [h₂,h₄,Finset.add_sum_erase s x ha,(hx a).2]

theorem winner_loss [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (hk : k ∈ s) (hx : ∀ g, Valid (X g)) (hy : ∀ g, Valid (Y g))
    (hm : Valid M) (he : ∀ σ, ∃ g ∈ s, M σ = X g σ)
    (hl : Measurable L) (hw : ∀ σ, L σ ∈ s ∧ ∀ k ∈ s, Y k σ ≤ Y (L σ) σ) :
    loss vacuum ({σ | L σ = k}.indicator 1) (X k) ≤
      1 + (∑ g ∈ s, ∫ σ, X g σ ∂vacuum) - 2 * (∫ σ, M σ ∂vacuum) +
        4 * ∑ g ∈ s, loss vacuum (X g) (Y g) := by
  have h₀ := (show Valid (1 : Reading) from ⟨measurable_const,
    fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask (hl (measurableSet_singleton k))
  have h₁ := integrable_finsetSum s (fun g _ => (hx g).int vacuum)
  have h₂ := integrable_finsetSum s (fun g _ => ((hx g).gap (hy g)).int vacuum)
  have hc : Integrable (fun _ : Spin => (1 : ℝ)) vacuum := integrable_const _
  have hp := (hm.int vacuum).const_mul (2:ℝ)
  have hq := h₂.const_mul (4:ℝ)
  have hh := integral_mono ((h₀.gap (hx k)).int vacuum) (((hc.add h₁).sub hp).add hq)
    (fun σ => by
      obtain ⟨g,hg,hg'⟩ := he σ
      change |{τ | L τ = k}.indicator (1 : Reading) σ - X k σ| ≤
        1 + (∑ a ∈ s, X a σ) - 2 * M σ + 4 * ∑ a ∈ s, |X a σ - Y a σ|
      rw [hg']
      simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using
        loss_at (x := fun a => X a σ) (y := fun a => Y a σ) hk
          (fun a => (hx a).2 σ) (hw σ).1 hg ((hw σ).2 g hg))
  rw [integral_add' ((hc.add h₁).sub hp) hq,integral_sub' (hc.add h₁) hp,
    integral_add' hc h₁,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_const_mul,integral_finsetSum s (fun g _ => (hx g).int vacuum),
    integral_finsetSum s (fun g _ => ((hx g).gap (hy g)).int vacuum)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
