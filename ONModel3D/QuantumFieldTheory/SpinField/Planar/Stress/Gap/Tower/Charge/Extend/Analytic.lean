module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Point

/-! # Continuation of a one-shell identity along separated configurations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {τ : Fin 3 × Fin 3 → ι}
    {i j : ι} {v : Tier.Ward.Velocity} {t h : ℝ} {m : ℕ} {y : Config 2 m}

namespace Extend

open Visitor.Global (window window_center window_zero scaled_smooth scaled_compact)

theorem cons_injective (hy : Function.Injective y) (ht : 0 < t)
    (hs : ∀ a, 2*t < radius (y a)) : Function.Injective (Fin.cons 0 y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
  rintro ⟨a, ha⟩
  have h := hs a
  rw [ha] at h
  simp [radius] at h
  linarith

theorem gradient_separated (hy : Function.Injective y) (ht : 0 < t)
    (hs : ∀ a, 2*t < radius (y a)) :
    ∀ x ∈ tsupport (fderiv ℝ (window 0 ht)), Function.Injective (Fin.cons x (Fin.cons 0 y)) := by
  intro x hx
  refine Fin.cons_injective_iff.mpr ⟨?_, cons_injective hy ht hs⟩
  rintro ⟨a,rfl⟩
  cases a using Fin.cases with
  | zero => exact Visitor.outside_rim (window_center 0 ht) hx
  | succ a =>
    have ha : 2*t < radius (y a - 0) := by simpa using hs a
    exact Visitor.outside_rim (window_zero ht ha) hx

theorem extend_result (hj : PointSource.Joint ν Y H)
    (ht : 0 < t) (hh : 0 < h) (l : Fin m → ι)
    (hy : Function.Injective y) (hsep : ∀ a, 2*t < radius (y a))
    (he : ∀ x : Config 2 m, Function.Injective x → (∀ a, h < x a 2) →
      H (m+1) (Fin.cons j l) (Fin.cons 0 x) =
      Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t l x) :
    H (m+1) (Fin.cons j l) (Fin.cons 0 y) =
      Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t l y := by
  let F := fun x : Config 2 m => H (m+1) (Fin.cons j l) (Fin.cons 0 x)
  let G := fun x : Config 2 m => charge H τ (Fin.cons i l) (Fin.cons 0 x) v.field (window 0 ht)
  have hg (x : Config 2 m) :
      G x = Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t l x :=
    charge_result H τ i l x ht (fun q _ => v.homogeneous q)
  rw [← hg]
  refine exterior (F := F) (G := G) ht hh hy hsep ?_
    (fun x hx hs => (he x hx hs).trans (hg x).symm)
  intro p s hp hi hs
  let q := fun u => (Fin.cons (0 : Point 2) (p u) : Config 2 (m+1))
  have hq : AnalyticAt ℝ q s := Magnetic.analytic_cons 0 hp
  exact ⟨(hj.analytic (Fin.cons j l) (cons_injective hi ht hs)).comp (f := q) (x := s) hq,
    Magnetic.analytic_charge hj (Fin.cons i l) hq (gradient_separated hi ht hs)
      v.smooth (scaled_smooth ..) (scaled_compact _ ht) τ⟩

end Extend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
