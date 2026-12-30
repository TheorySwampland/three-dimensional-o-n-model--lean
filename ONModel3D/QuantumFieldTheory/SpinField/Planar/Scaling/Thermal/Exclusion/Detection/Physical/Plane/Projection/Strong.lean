module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union

/-! At a regular width, projection on the actual spins converges
in mean square to projection on the open magnetic neighborhood.
The initial approximation on the coupling can be arbitrary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory StatisticalMechanics Critical NonGaussian Metric QFTInfra.Foundation
open Recovery (location)
open Recovery.Block
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Exterior (Cylinder)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {K : Set (Point 2)} {hK : IsCompact K} {s : ℝ}
    (hs : Stable hK ν a atTop s) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hs' : 0 < s)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

include hs hν hS ha h hμ hs' hp hl hG hg ht

theorem Stable.cylinder (Y : Field 2 → ℝ)
    (hY : Cylinder (closure (thickening s K))ᶜ Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Y ∘ field S z (a n) |
      Recovery.Cell.information (location (a n) ⁻¹' thickening s K)]) (π n ξ) -
        (μ.toMeasure[Y | Recovery.Strong.Magnetic.info (thickening s K)]) (G ξ))^2 ∂ρ)
      atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := Recovery.Block.generates (thickening s K) μ
  simpa only [iSup_const,Set.iUnion_const] using
    Union.projection hS h (D := fun _ : Fin 1 => thickening s K) (b := fun _ => b)
      (fun _ => hb) (Union.contains _ _) hp hl hG hg ht hY.continuous hy
      (hs.error hν hS ha h hμ hs' hb hY hy)

theorem Stable.strong (hf : volume (frontier (thickening s K)) = 0)
    {X : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Z n |
      Recovery.Cell.information (location (a n) ⁻¹' thickening s K)]) (π n ξ) -
        (μ.toMeasure[X | Recovery.Strong.Magnetic.info (thickening s K)]) (G ξ))^2 ∂ρ)
      atTop (𝓝 0) := by
  let A := fun n (_ : Fin 1) => location (a n) ⁻¹' thickening s K
  have hc : Contains (thickening s K) a (fun n => ⋃ i, A n i) := by
    simp only [A,Set.iUnion_const]
    exact fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2
  have he := Union.Extend.strong hS hp hl hG hg ht hc
    (by simp only [A,iSup_const]; exact hs.cylinder hν hS ha h hμ hs' hp hl hG hg ht)
    (Union.whole hν hS ha h hμ isOpen_thickening hf hX) hX hZ hx
  simpa only [A,iSup_const] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
