module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! Separated rectangles can be observed through a common finite
length of magnetic records. The distant cylinder can lie in any
component of the complement of the closed union. -/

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

theorem error {b : I → ℕ → Cut} (hb : ∀ i, Generates (D i) μ (b i))
    {Y : Field 2 → ℝ} (hY : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Error ν S z a (fun n i => location (a n) ⁻¹' D i) b Y := by
  obtain ⟨E,hs,hT⟩ := remote hS z hY
  have hr := Unit.disjoint_others he hs
  refine Refresh.sequence (T := fun n i => location (a n) ⁻¹' others D E i)
    (B := fun n => location (a n) ⁻¹' E) hν hS ?_ ?_ hb ?_
    (fun i => (hd i).gap ha (hr i))
    (fun i => Distance.separated hν hS ha h hμ (hd i) (hb i) (hr i))
    hY.continuous.measurable (fun x => (abs_of_nonneg (hy x).1).trans_le (hy x).2)
    (.of_forall fun n => hT (a n))
  · exact .of_forall fun _ i j hj _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)
  · exact .of_forall fun _ _ _ hx => Or.inl hx
  exact fun _ _ hf => .of_forall fun _ => Set.preimage_mono hf.2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

include hp hl hG hg ht

theorem cylinder (Y : Field 2 → ℝ) (hY : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Y ∘ field S z (a n) |
      ⨆ i, Cell.information (location (a n) ⁻¹' D i)]) (π n ξ) -
        (μ.toMeasure[Y | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  choose b hb using fun i => Block.generates (D i) μ
  exact projection hS h hb (contains D a) hp hl hG hg ht hY.continuous hy
    (error hν hS ha h hμ hd he hb hY hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
