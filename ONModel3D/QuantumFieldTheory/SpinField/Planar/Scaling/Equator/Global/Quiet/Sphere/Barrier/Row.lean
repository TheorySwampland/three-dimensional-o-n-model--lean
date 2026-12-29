module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Fit

/-! Record only the mesh information needed to match a magnetic
wall. All convergence is along a single sequence of integer widths,
including its moving point readings and its collision estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical

def Points (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (K : Kernel 2) (n : ℕ → ℕ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
    ∀ (τ : ℕ → ℕ), Tendsto τ atTop atTop → ∀ x : ℕ → Fin m → Site,
      Tendsto (fun j => position (mesh (n (τ j))) ∘ x j) atTop (𝓝 y) →
      Tendsto (fun j => (z (mesh (n (τ j)))).val ^ m * spinMoment ν l (x j)) atTop (𝓝 (K m l y))

structure Row (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (K : Kernel 2) (Δ : ℝ) (n : ℕ → ℕ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  grows : Tendsto n atTop atTop
  conformal : (magneticExtension K).IsConformal (fun _ => Δ)
  bounded : BoundedOrbit (magneticExtension K) Δ
  points : Points ν z K n
  upper : ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
    (z (mesh (n j))).val ^ 2 * boxSum ν (n j) ≤ L * (n j : ℝ)^3
  lower : ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
    (Report.unit ν (n j))⁻¹ ≤ L * Report.scale z (n j)
  collision : ∀ (A d : ℕ) {C ε : ℝ}, 0 < C → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ k ≤ d, ∀ l : Fin k → Fin 2,
      Approximation.SmallRows ν A (n j) l (C / Report.unit ν (n j)) δ ε

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}

theorem Row.subseq (h : Row ν z K Δ n) {τ : ℕ → ℕ} (ht : Tendsto τ atTop atTop) :
    Row ν z K Δ (n ∘ τ) where
  free := h.free
  grows := h.grows.comp ht
  conformal := h.conformal
  bounded := h.bounded
  points := fun l y hy φ hφ => h.points l y hy _ (ht.comp hφ)
  upper := by
    obtain ⟨L,hL,hu⟩ := h.upper
    exact ⟨L,hL,ht.eventually hu⟩
  lower := by
    obtain ⟨L,hL,hu⟩ := h.lower
    exact ⟨L,hL,ht.eventually hu⟩
  collision := by
    intro A d C ε hC he
    obtain ⟨δ,hd,hu⟩ := h.collision A d hC he
    exact ⟨δ,hd,ht.eventually hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
