module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV

/-!
# Geometry of reports observed through an annulus

The records may include two additional local probes. The complete
color is required throughout the annulus, independently of which
records of the second color have been kept.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open QFTInfra.Foundation Height.Distance
open scoped Classical

structure Layout {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (T : Finset I)
    (S : Profile → I × Fin 2 → Observable) (c : Site) (R : ℝ) : Prop where
  comparable : N.Comparable
  inside : ∀ x : Site, ‖x-c‖ ≤ 40 * R → x ∈ box r
  distinct : Set.InjOn j (T : Set I)
  full : ∀ i : Nets.Label, i.1 = b → ∀ x ∈ N.footprint r ω i, ‖x-c‖ ≤ 40 * R →
    ∃ u ∈ T, j u = i
  measurable : ∀ u, Measurable fun p : Profile × SpinConfiguration 2 => S p.1 u p.2
  ordinary : ∀ x (u : I × Fin 2), u.1 ∈ T → S x u = kept N W ν r ω b j T x u
  few : Fintype.card I ≤ T.card + 2
  extra : ∀ i : I, i ∉ T → ∃ H : Set Site,
    (∀ x a, DependsOn (S x (i,a)) H) ∧ ∀ x ∈ H, ∀ y ∈ H, ‖x-y‖ ≤ 20 * N.length b

def Uniform (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (D a P : ℝ) : Prop :=
  ∃ ℓ₀ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), ℓ₀ ≤ N.length b →
    ∀ (j : I → Nets.Label) (T : Finset I) (S : Profile → I × Fin 2 → Observable)
      (c : Site) (R : ℝ), M * N.length b / 131072 ≤ R → R ≤ 4 * M * N.length b →
    Layout N W ν r ω b j T S c R →
    ∀ A B : Finset Site, (∀ x ∈ A, ‖x-c‖ ≤ 3 * R) → (∀ x ∈ B, 40 * R < ‖x-c‖) →
    (∫ η, Height.Endpoint.tv ν (S (Height.level N.k N.D η)) A B ∂Height.law.toMeasure)
      ≤ P * M ^ (3 : ℝ) * Real.exp (-(a * M))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
