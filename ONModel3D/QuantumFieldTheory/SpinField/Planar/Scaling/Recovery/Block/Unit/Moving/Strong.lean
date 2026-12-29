module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union

/-! Mean-square convergence of conditional expectations survives
arbitrary convergent motion of the faces. The original approximating
variables need not be localized on either side of the faces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit.Moving

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    {X : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}

include hν hS ha h hμ hp hl hG hg ht

theorem strong {I : Type} [Fintype I] {D : I → Set (Point 2)} {A : ℕ → I → Set Site}
    (hA : ∀ i, Moving (D i) a (fun n => A n i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Z n | ⨆ i, Cell.information (A n i)]) (π n ξ) -
      (μ.toMeasure[X | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  Union.strong_of_cylinder hν hS ha h hμ (fun i => (hA i).rectangular) hp hl hG hg ht
    (union_contains hA he) (cylinder hν hS ha h hμ hA he hp hl hG hg ht) hX hZ hx

theorem single {D : Set (Point 2)} {A : ℕ → Set Site} (hA : Moving D a A)
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Z n | Cell.information (A n)]) (π n ξ) -
      (μ.toMeasure[X | info D]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  simpa only [iSup_const,Set.iUnion_const] using strong hν hS ha h hμ hp hl hG hg ht
    (D := fun _ : Fin 1 => D) (A := fun n _ => A n) (fun _ => hA)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) hX hZ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit.Moving
