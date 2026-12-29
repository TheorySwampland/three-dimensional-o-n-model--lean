module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend

/-! # Strong projection on separated rectangular regions

The lattice approximants may read the entire sample. On a coupling
with a nonzero limiting field their projections onto the observed spins
converge in mean square to the magnetic projection on the open union. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Mesh (field)
open Strong.Exterior (Cylinder)
open Block.Unit (Rectangular others)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {I : Type} [Fintype I] {D : I → Set (Point 2)}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))

include hν hS ha h hμ hd he

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

include hp hl hG hg ht

omit he in
theorem strong_of_cylinder {A : ℕ → I → Set Site}
    (hc : Contains (⋃ i, D i) a (fun n => ⋃ i, A n i))
    (hu : ∀ Y : Field 2 → ℝ, Cylinder (closure (⋃ i, D i))ᶜ Y →
      (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Y ∘ field S z (a n) |
        ⨆ i, Cell.information (A n i)]) (π n ξ) -
        (μ.toMeasure[Y | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0))
    {X : Field 2 → ℝ} (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Z n | ⨆ i, Cell.information (A n i)]) (π n ξ) -
      (μ.toMeasure[X | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  Extend.strong hS hp hl hG hg ht hc hu (records hν hS ha h hμ hd hX) hX hZ hx

theorem strong
    {X : Field 2 → ℝ} (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Z n | ⨆ i, Cell.information (location (a n) ⁻¹' D i)]) (π n ξ) -
      (μ.toMeasure[X | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  strong_of_cylinder hν hS ha h hμ hd hp hl hG hg ht (contains D a)
    (cylinder hν hS ha h hμ hd he hp hl hG hg ht) hX hZ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
