module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! # Products of finite magnetic predictions at fixed length

The limit is taken in mean absolute error under the coupling.
The original local readings may depend on the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Cell (read mean)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : I → Set (Point 2)} {b : I → ℕ → Cut} {W : I → ℕ → Ω → ℝ} {Y : I → Ξ → ℝ}

theorem fixed_product (hS : IsRawField S) (hb : ∀ i, Generates (D i) μ (b i))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hw : ∀ i n, Measurable (W i n)) (hW : ∀ i n σ, W i n σ ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, Measurable (Y i)) (hY : ∀ i ξ, Y i ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, Tendsto (fun n => ∫ ξ, |W i n (π n ξ) - Y i ξ| ∂ρ) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun n => ∫ ξ,
      |(∏ i, mean ν (b i) j (field S z (a n)) (W i n)
          (read (b i) j (field S z (a n) (π n ξ)))) -
        ∏ i, (ρ[Y i | MeasurableSpace.comap (read (b i) j ∘ G) inferInstance]) ξ| ∂ρ)
      atTop (𝓝 0) := by
  let V (i : I) (n : ℕ) (ξ : Ξ) := mean ν (b i) j (field S z (a n)) (W i n)
    (read (b i) j (field S z (a n) (π n ξ)))
  have hv (i n) : Measurable (V i n) :=
    (Cell.measurable_row (b i) j (lattice_scaled hS z (a n)).1
      (mean ν (b i) j (field S z (a n)) (W i n))).comp (hp n)
  have hV (i n ξ) : V i n ξ ∈ Set.Icc (0:ℝ) 1 := Cell.mean_mem ν (b i) j _ (hW i n) _
  have hi (i n) : Integrable (V i n) ρ := Integrable.of_bound (hv i n).aestronglyMeasurable 1
    (.of_forall fun ξ => (Real.norm_of_nonneg (hV i n ξ).1).trans_le (hV i n ξ).2)
  exact product hi (fun _ => integrable_condExp) (fun i n => .of_forall (hV i n))
    (fun i => conditional_mem (hy i) (hY i) ((Cell.measurable_read (b i) j).comp hG).comap_le)
    (fun i => fixed hS (hb i) hp hl hG hg ht (hw i) (hW i) (hy i) (hY i) (hc i) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
