module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Collar

/-! Observable events on the two protected bands may inspect both
spins and all bond bits internal to the bands. Coupling the marks
gives pointwise agreement, before taking their conditional probabilities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open MeasureTheory StatisticalMechanics PhaseDiagram
open Ring.Lattice (band coupling)
open NonGaussian (betaChi)
open XY.Current (mem_internal)

variable {S T : Set Site} {E F : Set Sample} {J L : LatticeBond → ℝ} {K R : ℕ}

/-- All spin and bond queries made by an event are internal to S. -/
structure Local (S : Set Site) (E : Set Sample) : Prop where
  measurable : MeasurableSet E
  agree : ∀ ω ξ : Sample, (∀ x ∈ S, ω.1 x = ξ.1 x) →
    (∀ i e, e.1 ∈ S → target e ∈ S → ω.2 i e = ξ.2 i e) → (ω ∈ E ↔ ξ ∈ E)

namespace Local

theorem mono (h : Local S E) (hs : S ⊆ T) : Local T E :=
  ⟨h.measurable, fun ω ξ hx he => h.agree ω ξ (fun x h => hx x (hs h))
    (fun i e h₁ h₂ => he i e (hs h₁) (hs h₂))⟩

theorem compl (h : Local S E) : Local S Eᶜ :=
  ⟨h.measurable.compl, fun ω ξ hx he => not_congr (h.agree ω ξ hx he)⟩

theorem inter (h : Local S E) (h' : Local S F) : Local S (E ∩ F) :=
  ⟨h.measurable.inter h'.measurable, fun ω ξ hx he =>
    and_congr (h.agree ω ξ hx he) (h'.agree ω ξ hx he)⟩

theorem probability (h : Local S E) {σ τ : SpinConfiguration 2}
    (hx : ∀ x ∈ S, σ x = τ x) (he : ∀ e : LatticeBond, e.1 ∈ S → target e ∈ S → J e = L e) :
    kernel J σ E = kernel L τ E := by
  rw [kernel_apply J σ h.measurable, kernel_apply L τ h.measurable]
  apply congrArg uniform
  ext u
  refine h.agree _ _ hx fun i e h₁ h₂ => ?_
  simp only [sample, opening, hx _ h₁, hx _ h₂, he e h₁ h₂]

theorem depends (h : Local S E) (J : LatticeBond → ℝ) :
    DependsOn (fun σ => kernel J σ E) S :=
  fun _ _ hx => h.probability hx (fun _ _ _ => rfl)

/-- The probabilities conditioned on each spin configuration agree for
every temperature of the modified band. -/
theorem unchanged (h : Local (ends K R) E) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (b : ℝ) (σ : SpinConfiguration 2) :
    kernel (fun _ => betaChi) σ E = kernel (coupling K R b) σ E := by
  refine h.probability (fun _ _ => rfl) fun e h₁ _ => ?_
  refine (ite_eq_right (show e ∉ XY.Current.internalBonds (band K R) from ?_)).symm
  intro he
  have hx := (mem_internal.mp he).1
  exact Finset.disjoint_left.mp (disjoint hK hR (band K R)) ((mem_observed hx).mpr h₁) hx

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
