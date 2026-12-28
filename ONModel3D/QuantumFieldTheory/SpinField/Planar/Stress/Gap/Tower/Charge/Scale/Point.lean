module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Definition

/-!
# Independence of the observation radius at the origin

Two annuli separate the same central label from the spectators.
Their cutoffs differ by a test vanishing near every insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

open Visitor (unitShell compact_unitShell)
open Visitor.Global (window window_center window_zero scaled_smooth scaled_compact)
open WardFlux.Single (Killing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {t s h : ℝ}

theorem weight_continuous (hV : Continuous V) :
    Continuous (fun u => weight V Visitor.cutoff u) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact ((Visitor.cutoff_smooth.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := axis a))).mul ((continuous_apply b).comp hV)

theorem charge_result (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (i : ι) (l : Fin m → ι) (y : Config 2 m) (ht : 0 < t)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x) :
    charge H τ (Fin.cons i l) (Fin.cons 0 y) V (window 0 ht) =
      Flux.result H i τ (weight V Visitor.cutoff) k t l y :=
  charge_scale H τ (Fin.cons i l) (Fin.cons 0 y) ht hv

theorem Empty.result (h : Empty H τ) (hH : PointSource.Joint ν Y H)
    (i : ι) (l : Fin m → ι) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x)
    (ht : 0 < t) (hs : 0 < s)
    (hty : ∀ j, 2*t < radius (y j)) (hsy : ∀ j, 2*s < radius (y j)) :
    Flux.result H i τ (weight V Visitor.cutoff) k t l y =
      Flux.result H i τ (weight V Visitor.cutoff) k s l y := by
  have hi : Function.Injective (Fin.cons 0 y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨j,hj⟩
    have ha := hty j
    rw [hj] at ha
    simp [radius] at ha
    linarith
  have ha {q : ℝ} (hq : 0 < q) (hb : ∀ j, 2*q < radius (y j))
      (j : Fin (m+1)) :
      ⇑(window 0 hq) =ᶠ[𝓝 ((Fin.cons 0 y : Config 2 (m+1)) j)]
        fun _ => if j = 0 then 1 else 0 := by
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,ite_true]
      exact window_center 0 hq
    | succ j =>
      simp only [Fin.cons_succ,Fin.succ_ne_zero,ite_false]
      exact window_zero hq (by simpa only [sub_zero] using hb j)
  rw [← charge_result H τ i l y ht hv,← charge_result H τ i l y hs hv]
  exact h.congr hH (Fin.cons i l) hi hV hK (scaled_smooth ..) (scaled_compact _ ht)
    (fun j => ⟨_,ha ht hty j⟩) (scaled_smooth ..) (scaled_compact _ hs)
    (fun j => (ha ht hty j).trans (ha hs hsy j).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
