module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Intertwine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.System

/-! Build the reverse system on actual series of ordinary tests. -/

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

/-- Local identities on ordinary test vectors. Conditioning itself
can depend on the formal coordinates at every order. -/
structure Conditioning (b : ι → MvPowerSeries ι ℝ) (A : (ι →₀ ℕ) → Module.End ℝ E)
    (Γ : Site → (ι →₀ ℕ) → Module.End ℝ E) (parent : Site → Site) : Prop where
  root : ∀ i, ∀ᶠ n : ℕ in atTop, parent^[n] i = 0
  apply_twice : ∀ i e, lift (Γ i) (lift (Γ i) (embed e)) = lift (Γ i) (embed e)
  erase : ∀ i e, lift (Γ (parent i)) (backward b A (lift (Γ i) (embed e))) =
    lift (Γ (parent i)) (backward b A (embed e))

namespace Conditioning

variable (h : Conditioning b A Γ parent)
    (ha : ∀ i, constantCoeff (Letter.step F i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst (Letter.step F) (b i) = X i)
    (he : ∀ e, v (embed e) = subst (Letter.step F) (v (backward b A (embed e))))

def system : System F E (Series ι E) where
  value := v
  condition i := lift (Γ i)
  idempotent i := repeat_on_tests _ (h.apply_twice i)
  parent := parent
  root := h.root
  backward := backward b A
  erased i w := lift (Γ (parent i)) (backward b A w)
  delete _ _ := rfl
  cancel i := intertwine hb A (lift (Γ (parent i))) (lift (Γ i))
    (lift (Γ (parent i))) LinearMap.id (h.erase i)
  predict := A 0
  initial := term 0
  embed := embed
  restrict := backward_initial hb
  remainder := remainder
  reverse := reverse ha hb hab he

end Conditioning

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
