module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant

/-! Common thresholds for the order of the table and the radius at a record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Filter

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {η C₀ : ℝ} {F G : ℕ → ℕ → Prop}

/-- A single threshold in the order, followed by a single threshold in the
radius for a fixed record exponent and constant. -/
def Along (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (η C₀ : ℝ)
    (F : ℕ → ℕ → Prop) : Prop :=
  ∃ r₀ : ℕ, Late i j ν η C₀ fun R => ∀ r ≥ r₀, F R r

namespace Along

theorem mono (h : Along i j ν η C₀ F) (hf : ∀ R r, F R r → G R r) :
    Along i j ν η C₀ G := by
  obtain ⟨r₀, R₀, H⟩ := h
  exact ⟨r₀, R₀, fun R hR hrec r hr => hf _ _ (H R hR hrec r hr)⟩

theorem both (hf : Along i j ν η C₀ F) (hg : Along i j ν η C₀ G) :
    Along i j ν η C₀ (fun R r => F R r ∧ G R r) := by
  obtain ⟨r₀, R₀, h₀⟩ := hf
  obtain ⟨r₁, R₁, h₁⟩ := hg
  exact ⟨max r₀ r₁, max R₀ R₁, fun R hR hrec r hr =>
    ⟨h₀ R (le_of_max_le_left hR) hrec r (le_of_max_le_left hr),
     h₁ R (le_of_max_le_right hR) hrec r (le_of_max_le_right hr)⟩⟩

theorem radius {H : ℕ → Prop} (h : Late i j ν η C₀ H) :
    Along i j ν η C₀ (fun R _ => H R) := by
  obtain ⟨R₀, h₀⟩ := h
  exact ⟨0, R₀, fun R hR hrec _ _ => h₀ R hR hrec⟩

theorem order {H : ℕ → Prop} (h : ∀ᶠ r : ℕ in atTop, H r) :
    Along i j ν η C₀ (fun _ r => H r) := by
  obtain ⟨r₀, h₀⟩ := eventually_atTop.1 h
  exact ⟨r₀, 0, fun _ _ _ r hr => h₀ r hr⟩

theorem of_late {H : ℕ → Prop} (h : Late i j ν η C₀ H)
    (h' : ∀ᶠ r : ℕ in atTop, ∀ R : ℕ, H R → F R r) :
    Along i j ν η C₀ F := ((radius h).both (order h')).mono fun _ _ h => h.2 _ h.1

end Along

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
