module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Copies

/-! A section made of independent copies. The identifications of the sites
are kept explicit so they can later be used to compare the seam bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

open MeasureTheory LeeYang
open FixedCenter.Large.Cylinder (integral_reindex)
open FixedCenter.Large.Charge (Turn layerKernel ring ring_layer)

variable {N : ℕ+} {A S B : Type} [Fintype A] [Fintype S] [Fintype B]
  (e : A × S ≃ B)

/-- The sum of site potentials of the independent copies. -/
def copies (V : C(S → Spin N, ℝ)) : C(B → Spin N, ℝ) :=
  ⟨fun σ => ∑ a, V (fun x => σ (e (a,x))),
    continuous_finsetSum _ fun a _ =>
      V.continuous.comp (continuous_pi fun x => continuous_apply (e (a,x)))⟩

omit [Fintype S] [Fintype B] in
theorem copies_apply (V : C(S → Spin N, ℝ)) (σ : B → Spin N) :
    copies e V σ = ∑ a, V (fun x => σ (e (a,x))) := rfl

/-- Reindex all layers simultaneously, grouping each copy as one system. -/
theorem integral_product {I : Type} [Fintype I] (F : (I × S → Spin N) → ℂ) :
    (∫ σ, ∏ a, F (fun z => σ (z.1, e (a,z.2))) ∂prior (I × B) N) =
      (∫ η, F η ∂prior (I × S) N) ^ Fintype.card A := by
  let E : A × I × S ≃ I × B :=
    { toFun z := (z.2.1, e (z.1,z.2.2))
      invFun z := ((e.symm z.2).1, z.1, (e.symm z.2).2)
      left_inv z := by simp
      right_inv z := by simp }
  refine (integral_reindex E (fun ζ => ∏ a, F (fun z => ζ (a,z)))).trans ?_
  rw [Stiffness.Slab.integral_copies (A := A) (S := I × S) (N := N) (fun _ => F),
    Finset.prod_const, Finset.card_univ]

theorem ring_product (β : ℝ) (T : Turn N) (t : ℝ) (V : C(S → Spin N, ℝ)) (m : ℕ)
    (σ : Fin (m+1+1) → B → Spin N) :
    ring (layerKernel β (fun _ => T) (fun _ => t) (copies e V)) (m+1) σ =
      ∏ a, ring (layerKernel β (fun _ => T) (fun _ => t) V) (m+1)
        (fun k x => σ k (e (a,x))) := by
  simp only [ring_layer]
  rw [← Complex.exp_sum, Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun k _ => ?_)
  rw [← e.sum_comp, Fintype.sum_prod_type, copies_apply, Complex.ofReal_sum,
    Finset.sum_add_distrib, Finset.mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section
end
