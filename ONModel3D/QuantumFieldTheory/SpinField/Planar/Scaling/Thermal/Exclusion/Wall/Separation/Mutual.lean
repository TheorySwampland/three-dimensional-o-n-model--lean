module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Compare

/-! Equivalence of vanishing probabilities on varying angular
tables, in a form stable under restriction and conditional gluing. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory

variable {ι : Type*} {l : Filter ι} {D E A B : ι → Set Site} {μ ν ρ : ι → Measure Spin}

def Mutual (l : Filter ι) (D : ι → Set Site) (μ ν : ι → Measure Spin) : Prop :=
  Dominates l D μ ν ∧ Dominates l D ν μ

theorem Dominates.smaller (h : Dominates l D μ ν) (hs : ∀ᶠ i in l, E i ⊆ D i) :
    Dominates l E μ ν := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := h _ hε
  exact ⟨δ,hδ,(ht.and hs).mono fun _ hi X hx hd => hi.1 X hx (hd.mono hi.2)⟩

namespace Mutual

theorem symm (h : Mutual l D μ ν) : Mutual l D ν μ := ⟨h.2,h.1⟩

theorem trans (h : Mutual l D μ ν) (k : Mutual l D ν ρ) : Mutual l D μ ρ :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem smaller (h : Mutual l D μ ν) (hs : ∀ᶠ i in l, E i ⊆ D i) :
    Mutual l E μ ν := ⟨h.1.smaller hs,h.2.smaller hs⟩

theorem same (he : ∀ᶠ i in l, ∀ X : Reading, Valid X → DependsOn X (D i) →
    (∫ σ, X σ ∂μ i) = ∫ σ, X σ ∂ν i) : Mutual l D μ ν := by
  constructor
  · exact fun ε hε => ⟨ε,hε,he.mono fun i hi X hx hd => (hi X hx hd).symm.trans_lt⟩
  exact fun ε hε => ⟨ε,hε,he.mono fun i hi X hx hd => (hi X hx hd).trans_lt⟩

theorem glue (ha : Mutual l (fun i => E i ∩ A i) μ ν)
    (hb : Mutual l (fun i => E i ∩ B i) μ ν)
    (hs : ∀ᶠ i in l, A i ∩ B i ⊆ E i ∧ E i ⊆ A i ∪ B i ∧
      Side (A i) (B i) (E i) (μ i) ∧ Side (A i) (B i) (E i) (ν i) ∧
      Side (B i) (A i) (E i) (μ i) ∧ Side (B i) (A i) (E i) (ν i)) :
    Mutual l E μ ν := by
  have hd : Mutual l (fun i => A i ∩ B i) μ ν :=
    ha.smaller (hs.mono fun _ h => Set.subset_inter h.1 Set.inter_subset_left)
  exact ⟨ha.1.glue hb.1 hd.2 (hs.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩),
    ha.2.glue hb.2 hd.1 (hs.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)⟩

end Mutual
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
