module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Color

/-! Translate each marked radial probe at its own velocity. All
powers of the normalization are retained in the estimate. -/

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

variable {I : Type} {m : ℕ} (T : Grid.Table I) (z : Spacing → Spacing)
    (b : Spacing) (h : ℝ) {x : Fin m → Point 2} (l : Fin m → Fin 2)
    {v : Fin m → Point 2} {V : Jet}

theorem picked_eq (k : Fin m) (hv : V (x k) = translation (v k))
    (σ : SpinConfiguration 2) :
    picked (extend T z b h x) V (marks I l) k σ = (h ^ 4) ^ m * variation z b h x l v k σ := by
  let U := extend T z b h x
  have he : V (U.pos (marks I l k).1) = translation (v k) := hv
  rw [picked, translate_change U.pos U.velocity _ he]
  change (∑ d, v k d * (h ^ 4 * moving z b h (x k) (0, d) (l k) σ)) *
    (∏ i ∈ Finset.univ.erase k, h ^ 4 * signal z b h (x i) (l i) σ) = _
  rw [variation, Finset.prod_mul_distrib, ← Fin.prod_const m (h ^ 4),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

variable [Fintype I] {ν : Grid.Law} {a B M E : ℝ} {H : Potential}

theorem estimate (D : Plan (extend T z b h x) V H M)
    (ht : Response.Probe.Bounds ν h a B (extend T z b h x))
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (hH : ∀ y w, H w y = -H y w)
    (hd : ∀ i, (D i).Clear (marks I l)) (hv : ∀ k, V (x k) = translation (v k)) (c : ℝ)
    (j : (Fin 2 → I ⊕ Fin m) → Fin 2) (k : (Fin 3 → I ⊕ Fin m) → Fin 3)
    (hr : MeanAbs (joint ν (I ⊕ Fin m)).toMeasure
      (fun p => motionError ν (extend T z b h x) V H p *
        mark (extend T z b h x) (marks I l) ((h ^ 4) ^ m * c) p) E) :
    (h ^ 4) ^ m *
      |(∑ i, ∫ σ, variation z b h x l v i σ ∂ν.toMeasure) -
        ∫ σ, average ν D σ * (product z b h x l σ - c) ∂ν.toMeasure| ≤
      localCost ν D h a B ((h ^ 4) ^ m * c) m +
        farPrice ν (extend T z b h x) V H h a B ((h ^ 4) ^ m * c) M m j k + E := by
  have he := (integrated D ht hh ha hB hH (marks I l) hd ((h ^ 4) ^ m * c) j k hr).2
  have hp (i : Fin m) : picked (extend T z b h x) V (marks I l) i =
      fun σ => (h ^ 4) ^ m * variation z b h x l v i σ :=
    funext (picked_eq T z b h l i (hv i))
  simp only [hp, product_eq, ← mul_sub, mul_left_comm (average ν D _) ((h ^ 4) ^ m),
    integral_const_mul, ← Finset.mul_sum] at he
  rwa [abs_mul, abs_of_pos (by positivity : 0 < (h ^ 4) ^ m)] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
