module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse

/-! Verify formal Bayes elimination by ordinary mask equations at a single site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Filter MvPowerSeries Letter.Reverse Series

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F b : ι → MvPowerSeries ι ℝ}
    {A : (ι →₀ ℕ) → Module.End ℝ E}
    {Γ : Site → (ι →₀ ℕ) → Module.End ℝ E} {parent : Site → Site}
    {v : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}

variable {A₀ : Type} [Fintype A₀] {c : ℕ} {K : Channel c A₀}
    {m : Mask A₀ E}

/-- The single-site insertion and outside commutation concern only
real test vectors and the same ordinary channel pull. -/
structure Insertion (b : ι → MvPowerSeries ι ℝ) (A : (ι →₀ ℕ) → Module.End ℝ E)
    (Γ : Site → (ι →₀ ℕ) → Module.End ℝ E) (m : Mask A₀ E) (K : Channel c A₀) : Prop where
  outside : ∀ {i : Site} {S : Finset Site}, i ∉ S → ∀ x e,
    lift (Γ i) (embed (m.mark S x e)) = linear (m.mark S x) (lift (Γ i) (embed e))
  insert : ∀ (i : Site) x e,
    lift (Γ i) (linear (m.mark {i} x) (backward b A (embed e))) =
    lift (Γ i) (backward b A (embed (m.pull K {i} x e)))

theorem Insertion.bayes (hi : Insertion b A Γ m K) (h : Conditioning b A Γ parent)
    (ha : ∀ i, constantCoeff (Letter.step F i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst (Letter.step F) (b i) = X i)
    (he : ∀ e, v (embed e) = subst (Letter.step F) (v (backward b A (embed e)))) :
    Bayes K (h.system ha hb hab he) (m.events ι) := by
  constructor
  · intro i S hS x
    refine commute_on_tests (lift (Γ i)) (linear (m.mark S x)) (fun e => ?_)
    rw [linear_embed]
    exact hi.outside hS x e
  intro i x
  refine intertwine hb A ((lift (Γ i)).comp (linear (m.mark {i} x))) LinearMap.id
    (lift (Γ i)) ((m.events ι).pull K {i} x) (fun e => ?_)
  rw [m.pull_embed]
  exact hi.insert i x e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
