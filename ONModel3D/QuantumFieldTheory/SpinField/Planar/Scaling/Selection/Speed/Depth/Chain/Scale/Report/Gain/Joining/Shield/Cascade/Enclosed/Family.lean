module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Aggregate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Enumerate the children only after fixing their cylinders. Their unshifted product is always evaluated on the very same lattice field. -/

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

theorem control_one (h : ProductControl ν A) : 1 ≤ A := by
  let Z : Fin 1 → Observable := fun _ _ => 1
  have hb (i : Fin 1) : IsBoundedObservable (Z i) :=
    ⟨measurable_const,1,fun _ => le_of_eq (abs_one)⟩
  have hp (i : Fin 1) : prediction (Z i) 2 = 1 := by
    rw [Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Wall.positive_prediction
      (by decide) (hb i) (fun _ => zero_le_one)]
    simp [Z]
  have hs : ApartAt (fun _ : Fin 1 => 0) (fun _ => 2) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have hw := h (fun _ => le_rfl) hs hb (fun _ _ _ _ => rfl)
  simp only [hp,Finset.prod_const_one,pow_one,mul_one] at hw
  simpa [Construction.Transfer.productWord,Z] using hw

theorem island_family (hS : IsRawField S) (z : Spacing → Spacing) (ha : Vanishing a)
    (hr : ∀ i, (r i).val < (R i).val)
    (hx : ∀ i, Exterior.Cylinder {w | Critical.Interaction.radius (w - x i) < (r i).val} (X i))
    (h : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ k in atTop, ∀ i, IsBoundedObservable (island S z (a k) (x i) (X i)) ∧
      DependsOn (island S z (a k) (x i) (X i)) (box (extent (a k) (R i)) : Set Site) ∧
      ∀ σ, island S z (a k) (x i) (X i) σ ∈ Set.Icc (0:ℝ) 1 :=
  eventually_all.mpr fun i => island_local hS z ha (hr i) (hx i) (h i)

theorem island_product (ν : ProbabilityMeasure (SpinConfiguration 2))
    (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (x : ι → Point 2) (X : ι → Field 2 → ℝ) (e : Fin (Fintype.card ι) ≃ ι) :
    Construction.Transfer.productWord ν (fun i => island S z b (x (e i)) (X (e i)))
        (fun i => snap b (x (e i))) =
      ∫ σ, ∏ i, X i (sample S z b σ) ∂ν.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact Fintype.prod_equiv e _ _ fun i => island_shift S z b (x (e i)) (X (e i)) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
