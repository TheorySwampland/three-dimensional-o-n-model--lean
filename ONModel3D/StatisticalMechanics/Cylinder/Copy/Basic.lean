module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Operator
import Mathlib.Tactic

/-! A fixed energy and momentum cut out a linear space of intertwiners.
Taking the span in the definition of copies has no effect at one energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module

variable {N d L : ℕ+} {β lead E : ℝ} {R : Action N d} {p : Option Momentum}
    {F H : Carrier d →ₗ[ℂ] Wave N L}

theorem zero (β lead : ℝ) (L : ℕ+) (R : Action N d) (p : Option Momentum) (E : ℝ) :
    IsCopy β lead R p E (0 : Carrier d →ₗ[ℂ] Wave N L) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun x => ⟨?_,?_⟩⟩
  · exact Vacuum.mem_eigenspace.mp (Submodule.zero_mem _)
  intro k _ i s
  simp

theorem add (hF : IsCopy β lead R p E F) (hH : IsCopy β lead R p E H) :
    IsCopy β lead R p E (F+H) := by
  refine ⟨?_, fun x => ⟨?_,?_⟩⟩
  · intro g s t h x
    simp only [LinearMap.add_apply, ContinuousMap.add_apply, hF.1 g s t h x, hH.1 g s t h x]
  · exact Vacuum.mem_eigenspace.mp (Submodule.add_mem _
      (Vacuum.mem_eigenspace.mpr (hF.2 x).1) (Vacuum.mem_eigenspace.mpr (hH.2 x).1))
  intro k hk i s
  simp only [LinearMap.add_apply, ContinuousMap.add_apply, (hF.2 x).2 k hk i s,
    (hH.2 x).2 k hk i s,mul_add]

theorem smul (a : ℂ) (hF : IsCopy β lead R p E F) : IsCopy β lead R p E (a • F) := by
  refine ⟨?_, fun x => ⟨?_,?_⟩⟩
  · intro g s t h x
    simp only [LinearMap.smul_apply,ContinuousMap.smul_apply,hF.1 g s t h x]
  · exact Vacuum.mem_eigenspace.mp (Submodule.smul_mem _ a
      (Vacuum.mem_eigenspace.mpr (hF.2 x).1))
  intro k hk i s
  simp only [LinearMap.smul_apply, ContinuousMap.smul_apply, (hF.2 x).2 k hk i s,smul_eq_mul]
  ring

theorem mem_singleton : F ∈ copies β lead L R p {E} ↔ IsCopy β lead R p E F := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem F h =>
      obtain ⟨e,he,hF⟩ := h
      exact (Set.mem_singleton_iff.mp he) ▸ hF
    | zero => exact zero _ _ _ _ _ _
    | add _ _ _ _ h₁ h₂ => exact add h₁ h₂
    | smul a _ _ h₁ => exact smul a h₁
  exact fun h => Submodule.subset_span ⟨E,Set.mem_singleton _,h⟩

theorem mem_of_copy {I : Set ℝ} (hE : E ∈ I) (hF : IsCopy β lead R p E F) :
    F ∈ copies β lead L R p I :=
  Submodule.subset_span ⟨E,hE,hF⟩

theorem forget (hF : IsCopy β lead R p E F) : IsCopy β lead R none E F :=
  ⟨hF.1,fun x => ⟨(hF.2 x).1,fun _ hk => nomatch hk⟩⟩

theorem le_unlabelled (β lead : ℝ) (L : ℕ+) (R : Action N d) (p : Option Momentum)
    (I : Set ℝ) : copies β lead L R p I ≤ copies β lead L R none I := by
  refine Submodule.span_le.mpr ?_
  rintro F ⟨E,hE,hF⟩
  exact mem_of_copy hE (forget hF)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
