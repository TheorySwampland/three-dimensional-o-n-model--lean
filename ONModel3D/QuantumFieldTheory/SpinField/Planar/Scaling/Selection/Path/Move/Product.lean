module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Test

/-! Translate a product at the same actual displacement as its two
factors. The multiplier is itself evaluated at the shifted letter,
including its constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ℕ → ι → X} {A B : Family ι X (E →L[ℝ] F)}

theorem values_action (hA : BoundedCoeff l A) (hp : BoundedCoeff l p)
    (ha : Tendsto a l (𝓝 0)) (hy : ∀ᶠ m in atTop, y m =O[l] a) :
    Agree l a (values (Series.apply A p) y)
      (fun m i => values A y m i (values p y m i)) := by
  intro N
  filter_upwards [hy, eventually_ge_atTop N] with m hm hn
  exact (Secant.action hA hp (hm.trans_tendsto ha) m).trans (power hm ha (Nat.le_succ_of_le hn))

theorem Agree.action {f g : ℕ → ι → E} {U V : ℕ → ι → E →L[ℝ] F}
    (hA : Agree l a U V) (hp : Agree l a f g)
    (hB : ∀ᶠ m in atTop, V m =O[l] fun _ => (1:ℝ))
    (hf : ∀ᶠ m in atTop, f m =O[l] fun _ => (1:ℝ)) :
    Agree l a (fun m i => U m i (f m i)) (fun m i => V m i (g m i)) := by
  intro N
  filter_upwards [hA N, hp N, hB, hf] with m h₁ h₂ h₃ h₄
  have he := apply_bound h₁ h₄
  have he' := apply_bound h₃ h₂
  simp only [mul_one, _root_.sub_apply] at he
  simp only [one_mul, map_sub] at he'
  exact (he.add he').congr_left fun _ => sub_add_sub_cancel _ _ _

theorem Translates.values_at (h : Translates l a x p q) (hp : BoundedCoeff l p)
    (hq : BoundedCoeff l q) (ha : Tendsto a l (𝓝 0)) (hx : Tendsto x l (𝓝 0))
    {t : κ → ι} (ht : Tendsto t b l) {z : ℕ → κ → X}
    (hz : ∀ᶠ m in atTop, z m =O[b] (a ∘ t)) :
    Agree b (a ∘ t) (values (q ∘ t) z)
      (values (p ∘ t) ((fun _ => x ∘ t) + z)) :=
  fun N => h.evaluate hp hq ha hx ht hz N

theorem Translates.action (hf : Translates l a x A B) (hg : Translates l a x p q)
    (hA : BoundedCoeff l A) (hB : BoundedCoeff l B)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ha : PositiveScale l a) (hx : x =O[l] a) :
    Translates l a x (Series.apply A p) (Series.apply B q) := by
  have hx' := hx.trans_tendsto ha.zero
  refine Translates.of_evaluation (Secant.apply_bounded hA hp)
    (Secant.apply_bounded hB hq) ha hx' ?_
  intro y hy
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have h₀ := ha.zero.comp ht
  let z := fun _ : ℕ => y
  let r := (fun _ : ℕ => x ∘ (Prod.fst : ι × X → ι)) + z
  have hz : ∀ᶠ m in atTop, z m =O[l ×ˢ ⊤] (a ∘ Prod.fst) := Eventually.of_forall fun _ => hy
  have hr : ∀ᶠ m in atTop, r m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => (hx.comp_tendsto ht).add hy
  have h₁ := hf.values_at hA hB ha.zero hx' ht hz
  have h₂ := hg.values_at hp hq ha.zero hx' ht hz
  have h₃ := h₁.action h₂
    (hr.mono fun m hm => (bounded_reindex hA ht).jet_le (hm.trans_tendsto h₀) m)
    (hz.mono fun m hm => (bounded_reindex hq ht).jet_le (hm.trans_tendsto h₀) m)
  exact (values_action (bounded_reindex hB ht) (bounded_reindex hq ht) h₀ hz).trans
    (h₃.trans (values_action (bounded_reindex hA ht) (bounded_reindex hp ht) h₀ hr).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
