module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Synthesis

/-! A finite expansion can remove the low states while vanishing on the centered test space at each nearby law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped InnerProductSpace

variable {I E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- A test invisible to every centered vector of the specified subspace. -/
def Silent (l : Filter I) (u : ∀ i, P → H i) (v : ∀ i, H i)
    (W : ∀ i, Submodule ℝ (H i)) (p : P) : Prop :=
  ∀ᶠ i in l, ∀ y ∈ W i, ⟪v i,y⟫_ℝ = 0 → ⟪u i p,y⟫_ℝ = 0

/-- A finite symmetric subtraction using labels that meet the restriction. -/
def Removal (T : E →L[ℝ] E) (u : P → E) (q : ℝ) (S : P → Prop) : Prop :=
  ∃ (m : ℕ) (x : Fin m → P) (w : Fin m → ℝ),
    (∀ j, S (x j)) ∧ ‖T-expansion (u ∘ x) w‖ < q

variable {ι : Type*} [Fintype ι] {l : Filter I} {u : ∀ i, P → H i}
    {v : ∀ i, H i} {W : ∀ i, Submodule ℝ (H i)} {x : ι → P}

theorem Silent.kills (h : ∀ j, Silent l u v W (x j)) (w : ι → ℝ) :
    ∀ᶠ i in l, Kills (expansion (u i ∘ x) w) (v i) (W i) := by
  have he : ∀ᶠ i in l, ∀ j, ∀ y ∈ W i, ⟪v i,y⟫_ℝ = 0 → ⟪u i (x j),y⟫_ℝ = 0 :=
    eventually_all.mpr h
  filter_upwards [he] with i hi y hy hz
  rw [expansion_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Function.comp_apply,hi j y hy hz,mul_zero,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
