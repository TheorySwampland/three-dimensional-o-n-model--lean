module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Eigenspace
import Mathlib.Tactic

/-! Embedding each multiplicity space at one energy in the maps from the
carrier to the transfer eigenspace. Compactness then gives finiteness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module

theorem rank_bound {U W : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup W] [Module ℂ W] (P : Submodule ℂ (U →ₗ[ℂ] W)) (Q : Submodule ℂ W)
    [Module.Finite ℂ Q] (h : ∀ f ∈ P, ∀ x, f x ∈ Q) :
    Module.Finite ℂ P ∧ finrank ℂ P ≤ finrank ℂ U * finrank ℂ Q := by
  let ι : P →ₗ[ℂ] U →ₗ[ℂ] Q :=
    { toFun := fun f => f.val.codRestrict Q (h _ f.property)
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl }
  have hi : Function.Injective ι := by
    intro f g he
    exact Subtype.ext <| LinearMap.ext fun x =>
      congrArg Subtype.val (DFunLike.congr_fun he x)
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_linearMap] at hr
  exact ⟨Module.Finite.of_injective ι hi, hr⟩

variable {N d L : ℕ+} {lead : ℝ}

theorem singleton_bound (β : ℝ) (h : lead ≠ 0) (L : ℕ+) (R : Action N d)
    (p : Option Momentum) (E : ℝ) :
    Module.Finite ℂ (copies β lead L R p {E}) ∧
      finrank ℂ (copies β lead L R p {E}) ≤ d.val *
        finrank ℂ (Module.End.eigenspace (Vacuum.B N L β) ((lead * Real.exp (-E) : ℝ) : ℂ)) := by
  have hz : ((lead * Real.exp (-E) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero h (Real.exp_pos _).ne')
  have := Vacuum.finite_eigenspace N L β hz
  have hb := rank_bound (copies β lead L R p {E})
    (Module.End.eigenspace (Vacuum.B N L β) ((lead * Real.exp (-E) : ℝ) : ℂ))
    (fun _ hf x => Vacuum.mem_eigenspace.mpr ((mem_singleton.mp hf).2 x).1)
  simpa only [Carrier, finrank_euclideanSpace_fin] using hb

theorem finite_singleton (β : ℝ) (h : lead ≠ 0) (L : ℕ+) (R : Action N d)
    (p : Option Momentum) (E : ℝ) : Module.Finite ℂ (copies β lead L R p {E}) :=
  (singleton_bound β h L R p E).1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
