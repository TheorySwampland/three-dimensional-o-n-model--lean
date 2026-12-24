module

public import ONModel3D.StatisticalMechanics.LeeYang.Mark
import Mathlib.MeasureTheory.Integral.Pi

/-! The integral of a product over disjoint copies of a finite system is the
product of the integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory LeeYang

variable {A S : Type} [Fintype A] [Fintype S] {N : ℕ+}


/-- Reading the copies one by one preserves the uniform law. -/
theorem copies_preserving : MeasurePreserving (MeasurableEquiv.curry A S (Spin N)).symm
    (Measure.pi fun _ : A => prior S N) (prior (A × S) N) := by
  refine ⟨(MeasurableEquiv.curry A S (Spin N)).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (MeasurableEquiv.curry A S (Spin N)).symm.measurable (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.curry A S (Spin N)).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun a => Set.univ.pi fun b => s (a,b) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
    rfl
  rw [he, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun a _ => Measure.pi_pi _ _

theorem integral_copies {𝕜 : Type*} [RCLike 𝕜] (G : A → (S → Spin N) → 𝕜) :
    (∫ ζ : A × S → Spin N, ∏ a, G a (fun s => ζ (a,s)) ∂prior (A × S) N) =
      ∏ a, ∫ η, G a η ∂prior S N := by
  have h := (copies_preserving (A := A) (S := S) (N := N)).integral_comp'
    (fun ζ : A × S → Spin N => ∏ a, G a (fun s => ζ (a,s)))
  rw [← h]
  exact integral_fintype_prod_eq_prod (μ := fun _ : A => prior S N) G

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
