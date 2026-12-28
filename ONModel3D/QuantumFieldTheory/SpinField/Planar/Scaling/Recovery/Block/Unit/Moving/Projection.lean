module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! Magnetic prediction on a finite union of moving rectangles.
For each record the other records and the remote test are kept
together. All records use the same cutoff before the mesh is refined. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit.Moving

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Mesh (field)
open Strong.Exterior (Cylinder)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {I : Type} [Fintype I] {D : I → Set (Point 2)} {A : ℕ → I → Set Site}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hA : ∀ i, Moving (D i) a (fun n => A n i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))

include hν hS ha h hμ hA he

theorem response {E : Set (Point 2)} {B : ℕ → Set Site}
    (hB : Near E a B) (hs : ∀ i, Disjoint (closure (D i)) (closure E))
    {b : I → ℕ → Cut} (hb : ∀ i, Generates (D i) μ (b i))
    {Y : Field 2 → ℝ} (hy : Measurable Y) (hY : ∀ x, |Y x| ≤ 1)
    (hT : ∀ᶠ n in atTop, DependsOn (Y ∘ field S z (a n)) (B n)) :
    Union.Error ν S z a A b Y := by
  have hr := disjoint_others he hs
  have hn := Near.others (fun i => (hA i).near) hB
  refine Refresh.sequence (T := fun n i => B n ∪ ⋃ j : {j // j ≠ i}, A n j.val)
    hν hS ?_ ?_ hb (fun i => (hA i).contains)
    (fun i => (hA i).gap ha (hn i) (hr i))
    (fun i => (hA i).prediction hν hS ha h hμ (hb i) (hn i) (hr i)) hy hY hT
  · exact .of_forall fun _ i j hj _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)
  exact .of_forall fun _ _ _ hx => Or.inl hx

theorem error {b : I → ℕ → Cut} (hb : ∀ i, Generates (D i) μ (b i))
    {Y : Field 2 → ℝ} (hY : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Union.Error ν S z a A b Y := by
  obtain ⟨E,hs,hT⟩ := Union.remote hS z hY
  exact response hν hS ha h hμ hA he (Near.preimage E a) hs hb hY.continuous.measurable
    (fun x => (abs_of_nonneg (hy x).1).trans_le (hy x).2) (.of_forall fun n => hT (a n))

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

theorem cylinder (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (Y : Field 2 → ℝ) (hY : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Y ∘ field S z (a n) |
      ⨆ i, Cell.information (A n i)]) (π n ξ) -
        (μ.toMeasure[Y | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  choose b hb using fun i => Block.generates (D i) μ
  exact Union.projection hS h hb (union_contains hA he) hp hl hG hg ht hY.continuous hy
    (error hν hS ha h hμ hA he hb hY hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit.Moving
