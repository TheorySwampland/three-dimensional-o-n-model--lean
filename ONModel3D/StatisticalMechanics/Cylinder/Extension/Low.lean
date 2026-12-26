module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Maximum
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Invariance

/-! A uniform Casimir bound for every type occurring below a rescaled energy cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

variable {f g : Wave N L} {A : ℝ} {z : ℂ}

variable {R : Action N d} {p : Option Momentum} {F : Carrier d →ₗ[ℂ] Wave N L}

variable {c : ℝ}
open Casimir (D)

theorem exists_copy {I : Set ℝ} (hn : copies β b L R p I ≠ ⊥) :
    ∃ E ∈ I, ∃ F : Carrier d →ₗ[ℂ] Wave N L, IsCopy β b R p E F ∧ F ≠ 0 := by
  by_contra! h
  apply hn
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro F ⟨E,hE,hF⟩
  rw [h E hE F hF]
  exact Submodule.zero_mem _

theorem low (hβ : 0 ≤ β) (hv : IsVacuumValue N L β b)
    (hR : IsType R) (hc : HasCasimir R c)
    (hn : copies β b L R p {E : ℝ | L.val * E ≤ B} ≠ ⊥) :
    c ≤ rate N β B * L.val := by
  obtain ⟨f,hp,hi,he⟩ := Vacuum.positive_invariant hv
  have hf : Weight β b f := ⟨hv.1, fun s => (hp s).1, hi, he⟩
  obtain ⟨E,hE,F,hF,hne⟩ := exists_copy hn
  exact hf.casimir_le hβ hE hR hc hF hne

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
