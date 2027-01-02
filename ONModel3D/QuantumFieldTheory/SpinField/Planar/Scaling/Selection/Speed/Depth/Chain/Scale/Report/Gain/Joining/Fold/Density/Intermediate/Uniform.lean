module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Intermediate.Space

/-! Select the last failed order at each index. An eventual estimate for every choice of one sample per index then gives one order for the whole set of samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate

open Filter
open scoped Classical

theorem uniform {l : Filter ℕ} {j : ℕ → ℕ} (hj : Tendsto j l atTop)
    {X : Type} [Nonempty X] (P : ℕ → ℕ → X → Prop)
    (hm : ∀ s i k x, i ≤ k → P s i x → P s k x)
    (h : ∀ x : ℕ → X, ∃ i : ℕ, 2 ≤ i ∧ ∀ᶠ s in l, P s i (x s)) :
    ∃ i : ℕ, 2 ≤ i ∧ ∀ᶠ s in l, ∀ x, P s i x := by
  let fails (s i : ℕ) := ∃ x, ¬ P s i x
  let order (s : ℕ) := Nat.findGreatest (fails s) (j s)
  have pick (s : ℕ) : ∃ x, fails s (order s) → ¬ P s (order s) x := by
    by_cases hs : fails s (order s)
    · exact ⟨hs.choose,fun _ => hs.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun hf => (hs hf).elim⟩
  choose x hx using pick
  obtain ⟨i,hi,he⟩ := h x
  refine ⟨i,hi,?_⟩
  filter_upwards [he,hj.eventually_ge_atTop i] with s hs hj w
  by_contra hn
  have hf : fails s i := ⟨w,hn⟩
  have h₁ : i ≤ order s := Nat.le_findGreatest hj hf
  have h₂ : fails s (order s) := Nat.findGreatest_spec hj hf
  exact hx s h₂ (hm s i (order s) _ h₁ hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate
end
