module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Eraser
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey

/-! Distances of reports as functions of the heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Distance

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Height Stress.Fixed.Construction.Mesh.Height.Distance

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open StatisticalMechanics Chain.Table
open Gap.Report (Test)

variable {U I K : Type} [MeasurableSpace U] [Fintype I] [Fintype K]
    {S : U → I × Fin 2 → Observable} {V : U → I → Axis → Fin 2 → Observable}
    {T : U → K × Fin 2 → Observable} {W : U → K → Axis → Fin 2 → Observable}

theorem boundary_test (ν : Grid.Law) (r : ℕ)
    (hS : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => V p.1 i b j p.2)
    (i : I) (b : Axis) :
    Gap.Report.Test (fun u => Chain.Table.boundaryDistance β ν r (S u) (V u) i b) 2 := by
  let Λ := box (r-1)
  let k : Kernel (U × Source I) (SpinConfiguration 2) :=
    (specification 2 β Λ).comap (fun p => p.2.1) measurable_snd.fst
  have hs (c) : Measurable fun p : (U × Source I) × SpinConfiguration 2 => S p.1.1 c p.2 :=
    (hS c).comp (measurable_fst.fst.prodMk measurable_snd)
  have hv (m a j) :
      Measurable fun p : (U × Source I) × SpinConfiguration 2 => V p.1.1 m a j p.2 :=
    (hV m a j).comp (measurable_fst.fst.prodMk measurable_snd)
  refine variation (ν.toMeasure.prod (Grid.noise I))
    (P := fun p => scoreLaw ν (S p.1) (V p.1) i b p.2)
    (Q := fun p => Posterior.wallLaw β Λ (S p.1) (V p.1) i b p.2) ?_ ?_ ?_ ?_
  · have hm := score_measurable (U := U × Source I) (q := Prod.snd)
      (S := fun p => S p.1) (V := fun p => V p.1) (P := fun _ => ν)
      (Kernel.const _ ν.toMeasure) (fun _ => rfl) hs hv i b measurable_snd
    exact hm
  · have hm := score_measurable (U := U × Source I) (q := Prod.snd)
      (S := fun p => S p.1) (V := fun p => V p.1)
      (P := fun p => updateLaw β Λ p.2.1) k (fun _ => rfl) hs hv i b measurable_snd
    exact hm
  · exact fun p => scoreLaw_probability (S := S p.1) (V := V p.1) ν (fun c => (hS c).comp measurable_prodMk_left)
      (fun m a j => (hV m a j).comp measurable_prodMk_left) i b p.2
  · exact fun p => scoreLaw_probability (S := S p.1) (V := V p.1) (updateLaw β Λ p.2.1)
      (fun c => (hS c).comp measurable_prodMk_left)
      (fun m a j => (hV m a j).comp measurable_prodMk_left) i b p.2

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Chain.Table
open Gap.Report (Test)

variable {U I K : Type} [MeasurableSpace U] [Fintype I] [Fintype K]
    {S : U → I × Fin 2 → Observable} {V : U → I → Axis → Fin 2 → Observable}
    {T : U → K × Fin 2 → Observable} {W : U → K → Axis → Fin 2 → Observable}

theorem change_nonneg (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (S : I × Fin 2 → Observable) (V : I → Axis → Fin 2 → Observable)
    (T : K × Fin 2 → Observable) (W : K → Axis → Fin 2 → Observable) (j : K) (b : Axis) :
    0 ≤ Chain.Table.changeDistance β ν r e S V T W j b := by
  exact le_min (integral_nonneg fun _ => tvDist_nonneg)
    (add_nonneg (integral_nonneg fun _ => tvDist_nonneg) (integral_nonneg fun _ => tvDist_nonneg))

theorem change_test (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (hS : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => V p.1 i b j p.2)
    (hT : ∀ i, Measurable fun p : U × SpinConfiguration 2 => T p.1 i p.2)
    (hW : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => W p.1 i b j p.2)
    (j : K) (b : Axis) :
    Gap.Report.Test (fun u => Chain.Table.changeDistance β ν r e (S u) (V u) (T u) (W u) j b) 2 := by
  have he := erase_test ν e hS hV hT hW j b
  exact ⟨he.1.min ((boundary_test ν r hS hV (e (some j)) b).1.add
    (boundary_test ν r hT hW j b).1), fun u => by
      rw [abs_of_nonneg (change_nonneg ..)]
      exact (min_le_left _ _).trans ((le_abs_self _).trans (he.2 u))⟩

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Minimum Chain.Table

variable {I K : Type} [Fintype I] [Fintype K]

variable (β) in
def distance (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Distance.Family I) (Y : Distance.Family K) (x : Profile) : K → Axis → ℝ :=
  Chain.Table.changeDistance β ν r e (X.signal x) (X.velocity x) (Y.signal x) (Y.velocity x)

theorem distance_test (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Distance.Family I) (Y : Distance.Family K) (j : K) (b : Axis) :
    Gap.Report.Test (fun x => distance β ν r e X Y x j b) 2 :=
  change_test ν r e X.measurable_signal X.measurable_velocity
    Y.measurable_signal Y.measurable_velocity j b

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Chain.Table Matrix

variable {I K : Type} [Fintype I] [Fintype K]
    {U : Type} [MeasurableSpace U] {μ : Measure U} {q : U → K → Axis → ℝ}

theorem distance_integrable (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Distance.Family I) (Y : Distance.Family K) (k : ℕ) (D : ℝ) (j : K) (b : Axis) :
    Integrable (fun ω => distance β ν r e X Y (level k D ω) j b) Height.law.toMeasure :=
  ((distance_test ν r e X Y j b).comp (show Measurable (level k D) from
    Measurable.of_eval (measurable_level k D))).integrable _

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Distance
end
