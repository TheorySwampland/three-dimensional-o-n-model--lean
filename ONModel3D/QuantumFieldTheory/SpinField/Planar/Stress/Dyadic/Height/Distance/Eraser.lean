module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Test

/-! # Deleting one report in varying plans

The remaining reports carry their original noise coordinates, as
specified by the common inclusion of the smaller sensor set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Chain.Table
open Gap.Report (Test)

variable {U I K : Type} [MeasurableSpace U] [Fintype I] [Fintype K]
    {S : U → I × Fin 2 → Observable} {V : U → I → Axis → Fin 2 → Observable}
    {T : U → K × Fin 2 → Observable} {W : U → K → Axis → Fin 2 → Observable}

theorem erase_test (ν : Grid.Law) (e : Option K ≃ I)
    (hS : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => V p.1 i b j p.2)
    (hT : ∀ i, Measurable fun p : U × SpinConfiguration 2 => T p.1 i p.2)
    (hW : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => W p.1 i b j p.2)
    (j : K) (b : Axis) :
    Test (fun u => eraseDistance ν e (S u) (V u) (T u) (W u) j b) 2 := by
  refine variation (ν.toMeasure.prod (Grid.noise I))
    (P := fun p => scoreLaw ν (S p.1) (V p.1) (e (some j)) b p.2)
    (Q := fun p => scoreLaw ν (T p.1) (W p.1) j b (omitReport e p.2)) ?_ ?_ ?_ ?_
  · have hm := score_measurable (U := U × Source I) (q := Prod.snd)
      (S := fun p => S p.1) (V := fun p => V p.1) (P := fun _ => ν)
      (Kernel.const _ ν.toMeasure) (fun _ => rfl)
      (fun c => (hS c).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun m a k => (hV m a k).comp (measurable_fst.fst.prodMk measurable_snd))
      (e (some j)) b measurable_snd
    exact hm
  · have hm := score_measurable (U := U × Source I) (q := fun p => omitReport e p.2)
      (S := fun p => T p.1) (V := fun p => W p.1) (P := fun _ => ν)
      (Kernel.const _ ν.toMeasure) (fun _ => rfl)
      (fun c => (hT c).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun m a k => (hW m a k).comp (measurable_fst.fst.prodMk measurable_snd))
      j b ((omitReport_preserving ν e).measurable.comp measurable_snd)
    exact hm
  · exact fun p => scoreLaw_probability (S := S p.1) (V := V p.1) ν (fun c => (hS c).comp measurable_prodMk_left)
      (fun m a k => (hV m a k).comp measurable_prodMk_left) (e (some j)) b p.2
  · exact fun p => scoreLaw_probability (S := T p.1) (V := W p.1) ν (fun c => (hT c).comp measurable_prodMk_left)
      (fun m a k => (hW m a k).comp measurable_prodMk_left) j b (omitReport e p.2)

theorem change_nonneg (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (S : I × Fin 2 → Observable) (V : I → Axis → Fin 2 → Observable)
    (T : K × Fin 2 → Observable) (W : K → Axis → Fin 2 → Observable) (j : K) (b : Axis) :
    0 ≤ changeDistance ν r e S V T W j b := by
  exact le_min (integral_nonneg fun _ => tvDist_nonneg)
    (add_nonneg (integral_nonneg fun _ => tvDist_nonneg) (integral_nonneg fun _ => tvDist_nonneg))

theorem change_test (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (hS : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => V p.1 i b j p.2)
    (hT : ∀ i, Measurable fun p : U × SpinConfiguration 2 => T p.1 i p.2)
    (hW : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => W p.1 i b j p.2)
    (j : K) (b : Axis) :
    Test (fun u => changeDistance ν r e (S u) (V u) (T u) (W u) j b) 2 := by
  have he := erase_test ν e hS hV hT hW j b
  exact ⟨he.1.min ((boundary_test ν r hS hV (e (some j)) b).1.add
    (boundary_test ν r hT hW j b).1), fun u => by
      rw [abs_of_nonneg (change_nonneg ..)]
      exact (min_le_left _ _).trans ((le_abs_self _).trans (he.2 u))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
