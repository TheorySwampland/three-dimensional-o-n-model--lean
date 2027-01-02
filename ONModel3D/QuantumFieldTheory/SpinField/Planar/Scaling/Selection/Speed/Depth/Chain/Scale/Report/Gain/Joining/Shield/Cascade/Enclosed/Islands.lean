module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Family
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Take the product estimate through the weak limit using fixed cylinders and the actual centers, with no independence assumption on the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Stress.Fixed
open Stress.Fixed.Gap.Compact (ApartAt ProductControl)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
    {X : ι → Field 2 → ℝ} {u : ι → ℝ} {A : ℝ}

theorem islands (hp : ProductControl ν A) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    (hr : ∀ i, (r i).val < (R i).val)
    (hx : ∀ i, Exterior.Cylinder {w | Critical.Interaction.radius (w - x i) < (r i).val} (X i))
    (h : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1)
    (hsep : Pairwise fun i j => 30*((R i).val + (R j).val) <
      Critical.Interaction.radius (x i - x j))
    (hu : ∀ i, ∀ᶠ k in atTop,
      prediction (island S z (a k) (x i) (X i)) (extent (a k) (R i)) ≤ u i) :
    (∫ ω, ∏ i, X i ω ∂μ.toMeasure) ≤ A^Fintype.card ι * ∏ i, u i := by
  let e := (Fintype.equivFin ι).symm
  have hsep' := mesh_apart ha (x := x ∘ e) (r := R ∘ e)
    (fun _ _ hij => hsep (e.injective.ne hij))
  have hl' := moving hS hl (tendsto_const_nhds (x := (0:ℝ)))
    (F := fun ω _ => ∏ i, X i ω)
    (continuous_finsetProd _ fun i _ => (hx i).continuous.comp continuous_fst)
    (fun ω _ => ⟨Finset.prod_nonneg fun i _ => (h i ω).1,
      (Finset.prod_le_prod₀ (fun i _ => (h i ω).1) (fun i _ => (h i ω).2)).trans_eq
        Finset.prod_const_one⟩)
  refine le_of_tendsto hl' ?_
  filter_upwards [hsep',island_family hS z ha hr hx h,eventually_all.mpr hu,
    eventually_all.mpr (fun i => (large ha (R i)).eventually_ge_atTop 2)]
    with k hs hk h₀ h₁
  rw [← island_product ν S z (a k) x X e,← Equiv.prod_comp e u]
  refine (le_abs_self _).trans ((hp (fun i => h₁ (e i)) hs (fun i => (hk (e i)).1)
    (fun i => (hk (e i)).2.1)).trans ?_)
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..)
    (fun i _ => h₀ (e i))) (pow_nonneg (zero_le_one.trans (control_one hp)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
