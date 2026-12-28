module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Reading

/-! A bounded test on a true spin wall. The normalized test
associated with a dominated positive reading can be chosen everywhere
in the unit interval, including all zero-denominator fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory StatisticalMechanics
open Wall (Observable Pair rim vacuum)

abbrev FunctionOnSpins := SpinConfiguration 2 → ℝ

structure Test (S : Set Site) (f : FunctionOnSpins) : Prop where
  measurable : Measurable f
  depends : DependsOn f S
  mem : ∀ σ, f σ ∈ Set.Icc (0:ℝ) 1

theorem Test.one (S : Set Site) : Test S (fun _ => 1) :=
  ⟨measurable_const,fun _ _ _ => rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem Test.ratio {S : Set Site} {f g : FunctionOnSpins}
    (hf : Measurable f) (hg : Measurable g)
    (hd : DependsOn f S) (he : DependsOn g S)
    (hn : ∀ σ, 0 ≤ f σ) (hl : f ≤ᵐ[vacuum] g) :
    ∃ a, Test S a ∧ ∀ᵐ σ ∂vacuum, f σ = g σ * a σ := by
  let a (σ : SpinConfiguration 2) := max 0 (min 1 (f σ / g σ))
  refine ⟨a,⟨measurable_const.max (measurable_const.min (hf.div hg)),?_,?_⟩,?_⟩
  · intro σ τ h
    unfold a
    rw [hd h,he h]
  · exact fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  filter_upwards [hl] with σ hs
  rcases (hn σ |>.trans hs).eq_or_lt with hz|hp
  · have hf' := le_antisymm (hs.trans_eq hz.symm) (hn σ)
    rw [← hz,zero_mul,hf']
  · have h₀ := div_nonneg (hn σ) hp.le
    have h₁ := (div_le_one hp).mpr hs
    unfold a
    rw [min_eq_right h₁,max_eq_right h₀,mul_div_cancel₀ _ hp.ne']

def value (p : Pair) (f : FunctionOnSpins) : ℝ :=
  ∫ σ, p.product σ * f σ ∂vacuum

/-- The test inequality concerns the two finite spin walls alone.
The measure is not divided by its total mass. -/
def Bound (p : Pair) (ε : ℝ) : Prop :=
  ∀ f g, Test (rim p.A : Set Site) f → Test (rim p.D : Set Site) g →
    value p (f*g) ≤ value p f * value p g + ε

/-- The inner and outer preparations are kept fixed while changing
the two walls on which their predictions are read. -/
structure Between (p : Pair) (A D : Finset Site) : Prop where
  near : DependsOn p.X (A : Set Site)
  far : DependsOn p.Y (D : Set Site)ᶜ
  nested : neighborhood A ⊆ D

namespace Between

variable {p : Pair} {A D : Finset Site}

theorem of_subset (ha : p.A ⊆ A) (hd : D ⊆ p.D) (hn : neighborhood A ⊆ D) :
    Between p A D :=
  ⟨p.near.mono (Finset.coe_subset.mpr ha),
    p.far.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hd)),hn⟩

def pair (h : Between p A D) : Pair where
  A := A
  D := D
  X := p.X
  Y := p.Y
  nested := h.nested
  near := h.near
  far := h.far
  near_nonneg := p.near_nonneg
  far_nonneg := p.far_nonneg

theorem source_eq (h : Between p A D) : source h.pair = source p := rfl

end Between

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
