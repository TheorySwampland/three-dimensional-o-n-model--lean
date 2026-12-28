module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Average

/-! With the ordinary spin product as the outer test, all local
tables appear centered and without their external probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Chain (Potential MeanAbs)
open Mesh.Chain.Detector (joint)

variable {I : Type} [Fintype I] {T : Grid.Table I} {z : Spacing → Spacing}
    {b : Spacing} {h a B E M : ℝ} {ν : Grid.Law} {m : ℕ}
    {x v : Fin m → Point 2} {l : Fin m → Fin 2} {V : Jet} {H : Potential}

theorem continuous_product (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (x : Fin m → Point 2) (l : Fin m → Fin 2) : Continuous (product z b h x l) :=
  continuous_finsetProd _ fun i _ => continuous_signal z b h (x i) (l i)

def center (ν : Grid.Law) (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (x : Fin m → Point 2) (l : Fin m → Fin 2) :=
  (h ^ 4) ^ m * ∫ σ, product z b h x l σ ∂ν.toMeasure

theorem centered (D : Plan (extend T z b h x) V H M)
    (ht : Response.Probe.Bounds ν h a B (extend T z b h x))
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (hH : ∀ y w, H w y = -H y w)
    (hd : ∀ i, (D i).Clear (marks I l)) (hv : ∀ i, V (x i) = translation (v i))
    (j : (Fin 2 → I ⊕ Fin m) → Fin 2) (k : (Fin 3 → I ⊕ Fin m) → Fin 3)
    (hr : MeanAbs (joint ν (I ⊕ Fin m)).toMeasure
      (fun p => motionError ν (extend T z b h x) V H p *
        mark (extend T z b h x) (marks I l) (center ν z b h x l) p) E) :
    (h ^ 4) ^ m *
      |(∑ i, ∫ σ, variation z b h x l v i σ ∂ν.toMeasure) -
        ∑ i, (D i).value ν (product z b h x l)| ≤
      localCost ν D h a B (center ν z b h x l) m +
        farPrice ν (extend T z b h x) V H h a B (center ν z b h x l) M m j k + E := by
  rw [← average_eq D ht hh ha hB (continuous_product z b h x l)]
  exact estimate T z b h l D ht hh ha hB hH hd hv _ j k hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
